/-
  Bernstein-type inequality for averages of a bounded function of i.i.d. rows, with the
  variance entering the Gaussian part: for `|h - m| ≤ c`, `Var h ≤ σ²`,
  `P(Σ_i (h(x_i) - m) ≥ a) ≤ exp(-a²/(4nσ²)) + exp(-a/(2c))`.
  Needed for the entrywise correlation bound at the sixth-moment cutoff (Hoeffding is too weak).
-/
import SelfNormalized.Section814Hoeffding

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.mp this).2
  linarith

/-- Bernstein's mgf bound: `E e^{uX} ≤ exp(u² σ²)` for `|X| ≤ c`, `EX = 0`, `EX² ≤ σ²`, `0 ≤ u ≤ 1/c`. -/
theorem mgf_bern_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : Measurable X) {c σ2 : ℝ} (hc : 0 < c) (hb : ∀ y, |X y| ≤ c)
    (h0 : ∫ y, X y ∂μ = 0) (hv : ∫ y, X y ^ 2 ∂μ ≤ σ2) {u : ℝ} (hu : 0 ≤ u) (huc : u * c ≤ 1) :
    ∫ y, Real.exp (u * X y) ∂μ ≤ Real.exp (u ^ 2 * σ2) := by
  have iX : Integrable X μ := (integrable_const c).mono' hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have iX2 : Integrable (fun y => X y ^ 2) μ := (integrable_const (c ^ 2)).mono'
    (hX.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
  have iE : Integrable (fun y => Real.exp (u * X y)) μ :=
    (integrable_const (Real.exp (|u| * c))).mono' (hX.const_mul u).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc u * X y ≤ |u * X y| := le_abs_self _
          _ = |u| * |X y| := abs_mul _ _
          _ ≤ |u| * c := mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _))
  have hpt : ∀ y, Real.exp (u * X y) ≤ 1 + u * X y + u ^ 2 * X y ^ 2 := by
    intro y
    have h1 : |u * X y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left (hb y) hu).trans huc
    have := exp_le_quad h1
    rw [mul_pow] at this; exact this
  have iR : Integrable (fun y => 1 + u * X y + u ^ 2 * X y ^ 2) μ :=
    ((integrable_const 1).add (iX.const_mul u)).add (iX2.const_mul _)
  calc ∫ y, Real.exp (u * X y) ∂μ ≤ ∫ y, (1 + u * X y + u ^ 2 * X y ^ 2) ∂μ :=
        integral_mono iE iR hpt
    _ = 1 + u * (∫ y, X y ∂μ) + u ^ 2 * ∫ y, X y ^ 2 ∂μ := by
        have := integral_add ((integrable_const (1:ℝ)).add (iX.const_mul u)) (iX2.const_mul (u ^ 2))
        have h2 := integral_add (integrable_const (1:ℝ)) (iX.const_mul u)
        simp only [Pi.add_apply] at this h2
        rw [this, h2, integral_const_mul, integral_const_mul]
        simp
    _ ≤ 1 + u ^ 2 * σ2 := by
        rw [h0, mul_zero, add_zero]
        have := mul_le_mul_of_nonneg_left hv (sq_nonneg u)
        linarith
    _ ≤ Real.exp (u ^ 2 * σ2) := by
        have := Real.add_one_le_exp (u ^ 2 * σ2); linarith

/-- Chernoff bound with the Bernstein mgf, at any admissible `u`. -/
theorem chernoff_bern_rows {β : Type*} [MeasurableSpace β] (P : ProbabilityMeasure β) {n : ℕ}
    {h : β → ℝ} (hh : Measurable h) {c σ2 : ℝ} (hc : 0 < c)
    (hb : ∀ y, |h y - ∫ z, h z ∂(P : Measure β)| ≤ c)
    (hv : ∫ y, (h y - ∫ z, h z ∂(P : Measure β)) ^ 2 ∂(P : Measure β) ≤ σ2)
    (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (huc : u * c ≤ 1) :
    (sample P n).real {x | a ≤ ∑ i, (h (x i) - ∫ z, h z ∂(P : Measure β))} ≤
      Real.exp (-u * a + n * (u ^ 2 * σ2)) := by
  set m := ∫ z, h z ∂(P : Measure β)
  set X : β → ℝ := fun y => h y - m
  have hX : Measurable X := hh.sub measurable_const
  have hX0 : ∫ y, X y ∂(P : Measure β) = 0 := by
    have iH : Integrable h (P : Measure β) := by
      have : Integrable X (P : Measure β) := (integrable_const c).mono' hX.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
      exact (this.add (integrable_const m)).congr
        (Filter.Eventually.of_forall fun y => by simp [X])
    simp only [X]; rw [integral_sub iH (integrable_const m)]; simp [m]
  have hS : Measurable fun x : Fin n → β => ∑ i, X (x i) :=
    Finset.measurable_sum _ fun i _ => hX.comp (measurable_pi_apply i)
  have hprod : ∫ x, Real.exp (u * ∑ i, X (x i)) ∂(sample P n) =
      ∏ i : Fin n, ∫ y, Real.exp (u * X y) ∂(P : Measure β) := by
    have : (fun x : Fin n → β => Real.exp (u * ∑ i, X (x i))) =
        fun x => ∏ i, Real.exp (u * X (x i)) := by
      funext x; rw [mul_sum, Real.exp_sum]
    rw [this]
    let ms : ∀ _ : Fin n, MeasureSpace β := fun _ => ⟨(P : Measure β)⟩
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => β)
      (fun i y => Real.exp (u * X y)) ms
      (fun _ => inferInstanceAs (SigmaFinite (P : Measure β)))
  have iE : Integrable (fun x : Fin n → β => Real.exp (u * ∑ i, X (x i))) (sample P n) := by
    refine (integrable_const (Real.exp (u * (n * c)))).mono' (hS.const_mul u).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    calc ∑ i, X (x i) ≤ ∑ _i : Fin n, c := sum_le_sum fun i _ => (le_abs_self _).trans (hb _)
      _ = n * c := by simp
  haveI : IsFiniteMeasure (sample P n) := inferInstance
  have hch : (sample P n).real {x | a ≤ ∑ i, X (x i)} ≤
      Real.exp (-u * a) * mgf (fun x => ∑ i, X (x i)) (sample P n) u :=
    measure_ge_le_exp_mul_mgf a hu iE
  have hmgf : mgf (fun x => ∑ i, X (x i)) (sample P n) u ≤ Real.exp (n * (u ^ 2 * σ2)) := by
    unfold mgf
    rw [hprod]
    calc ∏ i : Fin n, ∫ y, Real.exp (u * X y) ∂(P : Measure β)
        ≤ ∏ _i : Fin n, Real.exp (u ^ 2 * σ2) :=
          prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            fun i _ => mgf_bern_le hX hc hb hX0 hv hu huc
      _ = Real.exp (n * (u ^ 2 * σ2)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  calc (sample P n).real {x | a ≤ ∑ i, (h (x i) - m)}
      ≤ Real.exp (-u * a) * mgf (fun x => ∑ i, X (x i)) (sample P n) u := hch
    _ ≤ Real.exp (-u * a) * Real.exp (n * (u ^ 2 * σ2)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-u * a + n * (u ^ 2 * σ2)) := by rw [← Real.exp_add]

/-- **Bernstein's inequality** (one-sided, sum form). -/
theorem bernstein_rows {β : Type*} [MeasurableSpace β] (P : ProbabilityMeasure β) {n : ℕ}
    (hn : 0 < n) {h : β → ℝ} (hh : Measurable h) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2)
    (hb : ∀ y, |h y - ∫ z, h z ∂(P : Measure β)| ≤ c)
    (hv : ∫ y, (h y - ∫ z, h z ∂(P : Measure β)) ^ 2 ∂(P : Measure β) ≤ σ2)
    {a : ℝ} (ha : 0 ≤ a) :
    (sample P n).real {x | a ≤ ∑ i, (h (x i) - ∫ z, h z ∂(P : Measure β))} ≤
      Real.exp (-(a ^ 2 / (4 * n * σ2))) + Real.exp (-(a / (2 * c))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 := (Real.exp_pos (-(a ^ 2 / (4 * n * σ2)))).le
  have e2 := (Real.exp_pos (-(a / (2 * c)))).le
  by_cases hcase : a / (2 * n * σ2) * c ≤ 1
  · have := chernoff_bern_rows P (n := n) hh hc hb hv a (u := a / (2 * n * σ2)) (by positivity) hcase
    have ee : -(a / (2 * n * σ2)) * a + n * ((a / (2 * n * σ2)) ^ 2 * σ2) =
        -(a ^ 2 / (4 * n * σ2)) := by field_simp; ring
    rw [ee] at this; linarith
  · push_neg at hcase
    have := chernoff_bern_rows P (n := n) hh hc hb hv a (u := 1 / c) (by positivity)
      (by rw [div_mul_cancel₀ _ hc.ne'])
    have hlt : n * σ2 < a * c / 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hcase
      nlinarith
    have hle : -(1 / c) * a + n * ((1 / c) ^ 2 * σ2) ≤ -(a / (2 * c)) := by
      have : n * ((1 / c) ^ 2 * σ2) = (n * σ2) / c ^ 2 := by field_simp
      rw [this]
      have : (n * σ2) / c ^ 2 ≤ (a * c / 2) / c ^ 2 :=
        div_le_div_of_nonneg_right hlt.le (by positivity)
      have e3 : (a * c / 2) / c ^ 2 = a / (2 * c) := by field_simp; ring
      have e4 : -(1 / c) * a = -(a / c) := by ring
      have e5 : a / c = 2 * (a / (2 * c)) := by field_simp; ring
      linarith
    have := this.trans (Real.exp_le_exp.mpr hle)
    linarith

/-- **Two-sided Bernstein** for the row average. -/
theorem bernstein_avg {β : Type*} [MeasurableSpace β] (P : ProbabilityMeasure β) {n : ℕ}
    (hn : 0 < n) {h : β → ℝ} (hh : Measurable h) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2)
    (hb : ∀ y, |h y - ∫ z, h z ∂(P : Measure β)| ≤ c)
    (hv : ∫ y, (h y - ∫ z, h z ∂(P : Measure β)) ^ 2 ∂(P : Measure β) ≤ σ2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (sample P n).real {x | δ < |(∑ i, h (x i)) / n - ∫ z, h z ∂(P : Measure β)|} ≤
      2 * (Real.exp (-(n * δ ^ 2 / (4 * σ2))) + Real.exp (-(n * δ / (2 * c)))) := by
  set m := ∫ z, h z ∂(P : Measure β)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ x : Fin n → β, (∑ i, h (x i)) / n - m = (∑ i, (h (x i) - m)) / n := by
    intro x; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsub : {x : Fin n → β | δ < |(∑ i, h (x i)) / n - m|} ⊆
      {x | n * δ ≤ ∑ i, (h (x i) - m)} ∪ {x | n * δ ≤ ∑ i, ((fun y => -h y) (x i) -
        ∫ z, (fun y => -h y) z ∂(P : Measure β))} := by
    intro x hx
    simp only [Set.mem_setOf_eq, e x] at hx
    rw [lt_abs] at hx
    simp only [Set.mem_union, Set.mem_setOf_eq, integral_neg]
    rcases hx with h1 | h1
    · left; rw [lt_div_iff₀ hn'] at h1; linarith
    · right
      have h1' : δ < (-∑ i, (h (x i) - m)) / n := by rw [neg_div]; exact h1
      rw [lt_div_iff₀ hn'] at h1'
      have : ∑ i, (-h (x i) - -m) = -∑ i, (h (x i) - m) := by
        rw [← sum_neg_distrib]; congr 1; funext i; ring
      rw [this]; linarith
  have h1 := bernstein_rows P hn hh hc hσ hb hv (a := n * δ) (by positivity)
  have hb' : ∀ y, |(fun y => -h y) y - ∫ z, (fun y => -h y) z ∂(P : Measure β)| ≤ c := by
    intro y; simp only [integral_neg]
    rw [show -h y - -m = -(h y - m) by ring, abs_neg]; exact hb y
  have hv' : ∫ y, ((fun y => -h y) y - ∫ z, (fun y => -h y) z ∂(P : Measure β)) ^ 2
      ∂(P : Measure β) ≤ σ2 := by
    simp only [integral_neg]
    have : (fun y => (-h y - -m) ^ 2) = fun y => (h y - m) ^ 2 := by funext y; ring
    rw [this]; exact hv
  have h2 := bernstein_rows P hn hh.neg hc hσ hb' hv' (a := n * δ) (by positivity)
  have ex : Real.exp (-((n * δ) ^ 2 / (4 * n * σ2))) = Real.exp (-(n * δ ^ 2 / (4 * σ2))) := by
    congr 1; field_simp; ring
  rw [ex] at h1 h2
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
