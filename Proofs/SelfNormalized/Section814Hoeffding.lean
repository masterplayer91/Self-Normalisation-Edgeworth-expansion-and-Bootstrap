/-
  Hoeffding's inequality for averages of a bounded function of i.i.d. rows (not in Mathlib v4.19):
  for `|h - m| ≤ c` with `m = E h`, `P(Σ_i (h(x_i) - m) ≥ a) ≤ exp(-a²/(2 n c²))`, and the two-sided
  version with factor 2. Used for the per-column clamped moments (moderate Gram events).
-/
import SelfNormalized.Section814GateExtra

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem exp_le_chord {c x u : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (u * x) ≤ (c - x) / (2 * c) * Real.exp (-(u * c)) + (c + x) / (2 * c) * Real.exp (u * c) := by
  rw [abs_le] at hx
  have ha : 0 ≤ (c - x) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (c + x) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hab : (c - x) / (2 * c) + (c + x) / (2 * c) = 1 := by field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (-(u * c))) (Set.mem_univ (u * c)) ha hb hab
  simp only [smul_eq_mul] at h
  have e : (c - x) / (2 * c) * -(u * c) + (c + x) / (2 * c) * (u * c) = u * x := by
    field_simp; ring
  rw [e] at h
  exact h

/-- **Hoeffding's lemma** (cosh form). -/
theorem mgf_bounded_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : Measurable X) {c : ℝ} (hc : 0 < c) (hb : ∀ y, |X y| ≤ c)
    (h0 : ∫ y, X y ∂μ = 0) (u : ℝ) :
    ∫ y, Real.exp (u * X y) ∂μ ≤ Real.exp (u ^ 2 * c ^ 2 / 2) := by
  have iX : Integrable X μ := (integrable_const c).mono' hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have iE : Integrable (fun y => Real.exp (u * X y)) μ :=
    (integrable_const (Real.exp (|u| * c))).mono' (hX.const_mul u).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc u * X y ≤ |u * X y| := le_abs_self _
          _ = |u| * |X y| := abs_mul _ _
          _ ≤ |u| * c := mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _))
  have iR : Integrable (fun y => (c - X y) / (2 * c) * Real.exp (-(u * c)) +
      (c + X y) / (2 * c) * Real.exp (u * c)) μ :=
    ((((integrable_const c).sub iX).div_const _).mul_const _).add
      ((((integrable_const c).add iX).div_const _).mul_const _)
  have eR : (fun y => (c - X y) / (2 * c) * Real.exp (-(u * c)) +
      (c + X y) / (2 * c) * Real.exp (u * c)) = fun y =>
      (Real.exp (-(u * c)) + Real.exp (u * c)) / 2 +
        X y * ((Real.exp (u * c) - Real.exp (-(u * c))) / (2 * c)) := by
    funext y; field_simp; ring
  calc ∫ y, Real.exp (u * X y) ∂μ
      ≤ ∫ y, ((c - X y) / (2 * c) * Real.exp (-(u * c)) + (c + X y) / (2 * c) * Real.exp (u * c)) ∂μ :=
        integral_mono iE iR fun y => exp_le_chord hc (hb y)
    _ = Real.cosh (u * c) := by
        rw [eR, integral_add (integrable_const _) (iX.mul_const _), integral_mul_right, h0,
          Real.cosh_eq]
        simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, zero_mul, add_zero]
        ring_nf
    _ ≤ Real.exp ((u * c) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ = Real.exp (u ^ 2 * c ^ 2 / 2) := by ring_nf


/-- **Hoeffding's inequality** for a bounded centred function of i.i.d. rows. -/
theorem hoeffding_rows {β : Type*} [MeasurableSpace β] (P : ProbabilityMeasure β) {n : ℕ}
    (hn : 0 < n) {h : β → ℝ} (hh : Measurable h) {c : ℝ} (hc : 0 < c)
    (hb : ∀ y, |h y - ∫ z, h z ∂(P : Measure β)| ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    (sample P n).real {x | a ≤ ∑ i, (h (x i) - ∫ z, h z ∂(P : Measure β))} ≤
      Real.exp (-(a ^ 2 / (2 * n * c ^ 2))) := by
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
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := a / (n * c ^ 2)
  have hu : 0 ≤ u := by positivity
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
  have hmgf : mgf (fun x => ∑ i, X (x i)) (sample P n) u ≤ Real.exp (n * (u ^ 2 * c ^ 2 / 2)) := by
    unfold mgf
    rw [hprod]
    calc ∏ i : Fin n, ∫ y, Real.exp (u * X y) ∂(P : Measure β)
        ≤ ∏ _i : Fin n, Real.exp (u ^ 2 * c ^ 2 / 2) :=
          prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            fun i _ => mgf_bounded_le hX hc hb hX0 u
      _ = Real.exp (n * (u ^ 2 * c ^ 2 / 2)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  calc (sample P n).real {x | a ≤ ∑ i, (h (x i) - m)}
      ≤ Real.exp (-u * a) * mgf (fun x => ∑ i, X (x i)) (sample P n) u := hch
    _ ≤ Real.exp (-u * a) * Real.exp (n * (u ^ 2 * c ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(a ^ 2 / (2 * n * c ^ 2))) := by
        rw [← Real.exp_add]; congr 1; simp only [u]; field_simp; ring

/-- **Two-sided Hoeffding** for the row average. -/
theorem hoeffding_avg {β : Type*} [MeasurableSpace β] (P : ProbabilityMeasure β) {n : ℕ}
    (hn : 0 < n) {h : β → ℝ} (hh : Measurable h) {c : ℝ} (hc : 0 < c)
    (hb : ∀ y, |h y - ∫ z, h z ∂(P : Measure β)| ≤ c) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sample P n).real {x | δ < |(∑ i, h (x i)) / n - ∫ z, h z ∂(P : Measure β)|} ≤
      2 * Real.exp (-(n * δ ^ 2 / (2 * c ^ 2))) := by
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
  have h1 := hoeffding_rows P hn hh hc hb (a := n * δ) (by positivity)
  have hb' : ∀ y, |(fun y => -h y) y - ∫ z, (fun y => -h y) z ∂(P : Measure β)| ≤ c := by
    intro y; simp only [integral_neg]
    rw [show -h y - -m = -(h y - m) by ring, abs_neg]; exact hb y
  have h2 := hoeffding_rows P hn hh.neg hc hb' (a := n * δ) (by positivity)
  have ex : Real.exp (-((n * δ) ^ 2 / (2 * n * c ^ 2))) = Real.exp (-(n * δ ^ 2 / (2 * c ^ 2))) := by
    congr 1; field_simp; ring
  rw [ex] at h1 h2
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
