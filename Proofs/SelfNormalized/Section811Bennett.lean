/-
  §8.11, Lemma 8.11.1: Bennett's inequality [42] in the form used for the coarse scale event,
  the low-array covariances and the exceptional columns.

  `bennett_tail`: for i.i.d. rows with `g - E g ≤ c`, `Var g ≤ σ²` and `c δ ≥ σ²`,
  `P(Σᵢ (g(xᵢ) - E g) ≥ n δ) ≤ exp(-(n δ/(8c)) log(c δ/σ²))`.
  The logarithmic gain over Bernstein is what turns "deviation `C v` times the increment" into an
  exponent `C D`, because `c δ/σ²` is a positive power of `n` in every application.
-/
import SelfNormalized.Section811Gram

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- `eˣ - 1 - x ≤ x² e^{max(x,0)}`, from `1 + y ≤ eʸ` alone. -/
theorem exp_sub_one_sub_le (x : ℝ) : exp x - 1 - x ≤ x ^ 2 * exp (max x 0) := by
  have h1 : exp x - 1 - x ≤ x * (exp x - 1) := by
    -- equivalent to `exp x - 1 ≤ x exp x`, i.e. `1 - x ≤ e^{-x}`
    have := add_one_le_exp (-x)
    have hx : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x, exp_pos (-x)]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    have : exp x - 1 ≤ x * exp x := by
      have := add_one_le_exp (-x)
      have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos x]
    calc exp x - 1 - x ≤ x * (exp x - 1) := h1
      _ ≤ x * (x * exp x) := mul_le_mul_of_nonneg_left this hx
      _ = _ := by ring
  · rw [max_eq_right hx, exp_zero, mul_one]
    have : 0 ≤ 1 - exp x := by linarith [exp_le_one_iff.mpr hx]
    have h2 : 1 - exp x ≤ -x := by linarith [add_one_le_exp x]
    calc exp x - 1 - x ≤ x * (exp x - 1) := h1
      _ = (-x) * (1 - exp x) := by ring
      _ ≤ (-x) * (-x) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring

/-- One-row exponential moment for a variable bounded above. -/
theorem row_exp_moment_upper {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    (Z : α → ℝ) (Zm : Measurable Z) {V c σ2 lam : ℝ} (capAbs : ∀ y, |Z y| ≤ V)
    (cap : ∀ y, Z y ≤ c) (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (mean : (∫ y, Z y ∂(P : Measure α)) = 0) (var : (∫ y, Z y ^ 2 ∂(P : Measure α)) ≤ σ2) :
    (∫ y, exp (lam * Z y) ∂(P : Measure α)) ≤ exp (lam ^ 2 * σ2 * exp (lam * c)) := by
  set μ : Measure α := (P : Measure α)
  have Zi : Integrable Z μ := integrable_of_bound' Zm V capAbs
  have Z2i : Integrable (fun y => Z y ^ 2) μ :=
    integrable_of_bound' (Zm.pow_const 2) (V ^ 2) fun y => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (capAbs y) 2
  have Ei : Integrable (fun y => exp (lam * Z y)) μ :=
    integrable_of_bound' (measurable_const.mul Zm).exp (exp (lam * V)) fun y => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (capAbs y)) hlam)
  have pt : ∀ y, exp (lam * Z y) ≤ 1 + lam * Z y + exp (lam * c) * lam ^ 2 * Z y ^ 2 := by
    intro y
    have h := exp_sub_one_sub_le (lam * Z y)
    have hm : max (lam * Z y) 0 ≤ lam * c :=
      max_le (mul_le_mul_of_nonneg_left (cap y) hlam) (mul_nonneg hlam hc)
    have := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hm) (sq_nonneg (lam * Z y))
    nlinarith
  have i1 : Integrable (fun y => 1 + lam * Z y) μ := (integrable_const 1).add (Zi.const_mul lam)
  have i2 : Integrable (fun y => exp (lam * c) * lam ^ 2 * Z y ^ 2) μ := Z2i.const_mul _
  calc (∫ y, exp (lam * Z y) ∂μ) ≤ ∫ y, (1 + lam * Z y + exp (lam * c) * lam ^ 2 * Z y ^ 2) ∂μ :=
        integral_mono Ei (i1.add i2) pt
    _ = 1 + lam * (∫ y, Z y ∂μ) + exp (lam * c) * lam ^ 2 * ∫ y, Z y ^ 2 ∂μ := by
        rw [integral_add i1 i2, integral_add (integrable_const 1) (Zi.const_mul lam),
          integral_const_mul, integral_const_mul]
        simp
    _ ≤ 1 + lam ^ 2 * σ2 * exp (lam * c) := by
        rw [mean]
        have := mul_le_mul_of_nonneg_left var
          (mul_nonneg (exp_pos (lam * c)).le (sq_nonneg lam))
        nlinarith
    _ ≤ _ := by linarith [add_one_le_exp (lam ^ 2 * σ2 * exp (lam * c))]

/-- **Bennett's inequality.** For i.i.d. rows with `|g| ≤ V`, `g - E g ≤ c`, `Var g ≤ σ²`,
`0 < σ²` and `σ² ≤ c δ`: `P(Σᵢ (g(xᵢ) - E g) ≥ n δ) ≤ exp(-(n δ/(8c)) log(cδ/σ²))`. -/
theorem bennett_tail {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {n : ℕ}
    (g : α → ℝ) (gm : Measurable g) {V c σ2 δ : ℝ} (gb : ∀ y, |g y| ≤ V)
    (cap : ∀ y, g y - ∫ z, g z ∂(P : Measure α) ≤ c)
    (var : (∫ y, (g y - ∫ z, g z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) ≤ σ2)
    (hσ : 0 < σ2) (hc : 0 < c) (hδ : 0 < δ) (hu : σ2 ≤ c * δ) :
    (sample P n).real {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - ∫ z, g z ∂(P : Measure α))} ≤
      exp (-((n * δ / (8 * c)) * log (c * δ / σ2))) := by
  set μ : Measure α := (P : Measure α)
  set m := ∫ z, g z ∂μ
  set Z : α → ℝ := fun y => g y - m
  have Zm : Measurable Z := gm.sub measurable_const
  have gi : Integrable g μ := integrable_of_bound' gm V gb
  have mean : (∫ y, Z y ∂μ) = 0 := by
    simp only [Z]; rw [integral_sub gi (integrable_const m)]; simp [m]
  have capAbs : ∀ y, |Z y| ≤ V + |m| := fun y =>
    (abs_sub _ _).trans (by linarith [gb y])
  set u := c * δ / σ2 with hu_def
  have hu1 : 1 ≤ u := by rw [hu_def, le_div_iff₀ hσ]; linarith
  set s := log u with hs
  have hs0 : 0 ≤ s := log_nonneg hu1
  set lam := s / (4 * c) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have one := row_exp_moment_upper P Z Zm capAbs cap hc.le hlam0 mean var
  have prodE : (∫ x, exp (lam * ∑ i, Z (x i)) ∂sample P n) ≤
      exp (lam ^ 2 * σ2 * exp (lam * c)) ^ n := by
    have e : (fun x : Fin n → α => exp (lam * ∑ i, Z (x i))) =
        fun x => ∏ i, exp (lam * Z (x i)) := by
      funext x; rw [mul_sum, exp_sum]
    rw [e, sample_prod_integral P (fun _ y => exp (lam * Z y))]
    calc (∏ _i : Fin n, ∫ y, exp (lam * Z y) ∂μ) ≤ ∏ _i : Fin n, exp (lam ^ 2 * σ2 * exp (lam * c)) :=
          prod_le_prod (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) fun _ _ => one
      _ = _ := by simp
  set S : (Fin n → α) → ℝ := fun x => exp (lam * ∑ i, Z (x i))
  have Sm : Measurable S := by
    apply Measurable.exp; apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ => Zm.comp (measurable_pi_apply i)
  have Si : Integrable S (sample P n) := by
    refine integrable_of_bound' Sm (exp (lam * (n * (V + |m|)))) fun x => ?_
    rw [abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hlam0
    calc ∑ i, Z (x i) ≤ ∑ _i : Fin n, (V + |m|) :=
          sum_le_sum fun i _ => (le_abs_self _).trans (capAbs _)
      _ = n * (V + |m|) := by simp; ring
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) Si
    (exp (lam * (n * δ)))
  have sub : {x : Fin n → α | (n : ℝ) * δ ≤ ∑ i, (g (x i) - m)} ⊆
      {x | exp (lam * (n * δ)) ≤ S x} := fun x hx =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam0)
  have mono := measureReal_mono sub (μ := sample P n)
  have pos := exp_pos (lam * (n * δ))
  have key : (sample P n).real {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - m)} ≤
      exp (n * (lam ^ 2 * σ2 * exp (lam * c)) - lam * (n * δ)) := by
    rw [exp_sub, le_div_iff₀ pos]
    calc _ ≤ (sample P n).real {x | exp (lam * (n * δ)) ≤ S x} * exp (lam * (n * δ)) :=
          mul_le_mul_of_nonneg_right mono pos.le
      _ ≤ ∫ x, S x ∂sample P n := by rw [mul_comm]; exact mk
      _ ≤ _ := prodE
      _ = _ := by rw [← exp_nat_mul]
  refine key.trans (exp_le_exp.mpr ?_)
  -- arithmetic: `n λ² σ² e^{λc} - λ n δ ≤ -(nδ/(8c)) s`
  have hσ2 : σ2 = c * δ * exp (-s) := by
    rw [hs, exp_neg, exp_log (by linarith), hu_def]; field_simp
  have hlc : lam * c = s / 4 := by rw [hlam]; field_simp; ring
  rw [hlc, hσ2]
  have key2 : s * exp (-(3 * s / 4)) ≤ 2 := by
    have h := add_one_le_exp (3 * s / 4)
    have he : exp (-(3 * s / 4)) * exp (3 * s / 4) = 1 := by rw [← exp_add]; simp
    have hp := exp_pos (-(3 * s / 4))
    nlinarith
  have ee : exp (-s) * exp (s / 4) = exp (-(3 * s / 4)) := by rw [← exp_add]; ring_nf
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have expand : (n : ℝ) * (lam ^ 2 * (c * δ * exp (-s)) * exp (s / 4)) - lam * (n * δ) =
      (n * δ / c) * (s ^ 2 * exp (-(3 * s / 4)) / 16 - s / 4) := by
    rw [hlam, ← ee]; field_simp; ring
  rw [expand]
  have : s ^ 2 * exp (-(3 * s / 4)) / 16 - s / 4 ≤ -(s / 8) := by
    have := mul_le_mul_of_nonneg_left key2 hs0
    nlinarith
  have hnd : 0 ≤ (n : ℝ) * δ / c := by positivity
  calc (n * δ / c) * (s ^ 2 * exp (-(3 * s / 4)) / 16 - s / 4) ≤ (n * δ / c) * (-(s / 8)) :=
        mul_le_mul_of_nonneg_left this hnd
    _ = _ := by ring

/-- Two-sided Bennett: if `|g - E g| ≤ c`. -/
theorem bennett_two_sided {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {n : ℕ}
    (g : α → ℝ) (gm : Measurable g) {V c σ2 δ : ℝ} (gb : ∀ y, |g y| ≤ V)
    (cap : ∀ y, |g y - ∫ z, g z ∂(P : Measure α)| ≤ c)
    (var : (∫ y, (g y - ∫ z, g z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) ≤ σ2)
    (hσ : 0 < σ2) (hc : 0 < c) (hδ : 0 < δ) (hu : σ2 ≤ c * δ) :
    (sample P n).real {x | (n : ℝ) * δ ≤ |∑ i, (g (x i) - ∫ z, g z ∂(P : Measure α))|} ≤
      2 * exp (-((n * δ / (8 * c)) * log (c * δ / σ2))) := by
  set μ : Measure α := (P : Measure α)
  have up := bennett_tail P (n := n) g gm gb (fun y => (le_abs_self _).trans (cap y)) var hσ hc hδ hu
  have hneg : ∫ z, (-g) z ∂μ = -∫ z, g z ∂μ := integral_neg g
  have gb' : ∀ y, |(-g) y| ≤ V := fun y => by simp [gb y]
  have cap' : ∀ y, (-g) y - ∫ z, (-g) z ∂μ ≤ c := fun y => by
    rw [hneg]; simp only [Pi.neg_apply]
    have := neg_abs_le (g y - ∫ z, g z ∂μ); linarith [cap y]
  have var' : (∫ y, ((-g) y - ∫ z, (-g) z ∂μ) ^ 2 ∂μ) ≤ σ2 := by
    rw [hneg]; simp only [Pi.neg_apply]
    have : (fun y => (-g y - -∫ z, g z ∂μ) ^ 2) = fun y => (g y - ∫ z, g z ∂μ) ^ 2 := by
      funext y; ring
    rw [this]; exact var
  have down := bennett_tail P (n := n) (-g) gm.neg gb' cap' var' hσ hc hδ hu
  have sub : {x : Fin n → α | (n : ℝ) * δ ≤ |∑ i, (g (x i) - ∫ z, g z ∂μ)|} ⊆
      {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - ∫ z, g z ∂μ)} ∪
      {x | (n : ℝ) * δ ≤ ∑ i, ((-g) (x i) - ∫ z, (-g) z ∂μ)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hx ⊢
    rw [integral_neg]
    rcases le_abs'.mp hx with h | h
    · right
      have : ∑ i, (-g (x i) - -∫ z, g z ∂μ) = -∑ i, (g (x i) - ∫ z, g z ∂μ) := by
        rw [← sum_neg_distrib]; congr 1; funext i; ring
      rw [this]; linarith
    · left; exact h
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **The coarse covariance event.** For standardized rows (`dataClass`) and the full cutoff
`U = cut τ Y`, every truncated covariance average is within `δ` of its mean, simultaneously over
all `p²` pairs, except with probability at most `2 p² exp(-(n δ/(16 τ²)) log(2 τ² δ / M))`,
provided `M ≤ 2 τ² δ`. In the paper `δ = C_H v τ²/n`, so the exponent is `C_H D` up to the
logarithm of a positive power of `n`. -/
theorem coarse_covariance_event {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K τ δ : ℝ}
    (data : dataClass P M κ K) (hτ : 0 < τ) (hδ : 0 < δ) (hM : 0 < M) (hu : M ≤ 2 * τ ^ 2 * δ)
    {n : ℕ} :
    (sample P n).real {x | ∃ l m : Fin p, (n : ℝ) * δ ≤
        |∑ i, (cut τ (x i l) * cut τ (x i m) -
          ∫ y, cut τ (y l) * cut τ (y m) ∂(P : Measure (Vec p)))|} ≤
      2 * p ^ 2 * exp (-((n * δ / (8 * (2 * τ ^ 2))) * log (2 * τ ^ 2 * δ / M))) := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set g : Fin p → Fin p → Vec p → ℝ := fun l m y => cut τ (y l) * cut τ (y m)
  have gm : ∀ l m, Measurable (g l m) := fun l m =>
    ((cut_measurable τ).comp (measurable_pi_apply l)).mul
      ((cut_measurable τ).comp (measurable_pi_apply m))
  have gb : ∀ l m y, |g l m y| ≤ τ ^ 2 := fun l m y => by
    simp only [g]; rw [abs_mul, sq]
    exact mul_le_mul (abs_cut_cap hτ.le _) (abs_cut_cap hτ.le _) (abs_nonneg _) hτ.le
  have gi : ∀ l m, Integrable (g l m) μ := fun l m => integrable_of_bound' (gm l m) _ (gb l m)
  have cap : ∀ l m y, |g l m y - ∫ z, g l m z ∂μ| ≤ 2 * τ ^ 2 := fun l m y => by
    have : |∫ z, g l m z ∂μ| ≤ τ ^ 2 := by
      calc |∫ z, g l m z ∂μ| ≤ ∫ z, |g l m z| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, τ ^ 2 ∂μ := integral_mono (gi l m).abs (integrable_const _) (gb l m)
        _ = τ ^ 2 := by simp
    exact (abs_sub _ _).trans (by linarith [gb l m y])
  have var : ∀ l m, (∫ y, (g l m y - ∫ z, g l m z ∂μ) ^ 2 ∂μ) ≤ M := by
    intro l m
    refine (bounded_variance P (g l m) (gm l m) (gb l m)).trans ?_
    have pw : ∀ y : Vec p, g l m y ^ 2 ≤ (y l ^ 4 + y m ^ 4) / 2 := fun y => by
      simp only [g]
      have a1 : cut τ (y l) ^ 4 ≤ y l ^ 4 := by
        have h4 : ∀ z : ℝ, z ^ 4 = |z| ^ 4 := fun z => by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [h4, h4 (y l)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le τ (y l)) 4
      have a2 : cut τ (y m) ^ 4 ≤ y m ^ 4 := by
        have h4 : ∀ z : ℝ, z ^ 4 = |z| ^ 4 := fun z => by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [h4, h4 (y m)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le τ (y m)) 4
      nlinarith [sq_nonneg (cut τ (y l) ^ 2 - cut τ (y m) ^ 2)]
    have i4 : ∀ j, Integrable (fun y : Vec p => y j ^ 4) μ := fun j => (data.1 j).2.2.1
    have g2i : Integrable (fun y => g l m y ^ 2) μ :=
      integrable_of_bound' ((gm l m).pow_const 2) (τ ^ 4) fun y => by
        rw [abs_pow]
        calc |g l m y| ^ 2 ≤ (τ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (gb l m y) 2
          _ = τ ^ 4 := by ring
    calc (∫ y, g l m y ^ 2 ∂μ) ≤ ∫ y, (y l ^ 4 + y m ^ 4) / 2 ∂μ :=
          integral_mono g2i (((i4 l).add (i4 m)).div_const 2) pw
      _ = ((∫ y, y l ^ 4 ∂μ) + ∫ y, y m ^ 4 ∂μ) / 2 := by
          rw [integral_div, integral_add (i4 l) (i4 m)]
      _ ≤ (M + M) / 2 := by
          gcongr
          · exact (data.1 l).2.2.2
          · exact (data.1 m).2.2.2
      _ = M := by ring
  have each : ∀ l m, (sample P n).real {x | (n : ℝ) * δ ≤ |∑ i, (g l m (x i) - ∫ z, g l m z ∂μ)|} ≤
      2 * exp (-((n * δ / (8 * (2 * τ ^ 2))) * log (2 * τ ^ 2 * δ / M))) := fun l m =>
    bennett_two_sided P (g l m) (gm l m) (gb l m) (cap l m) (var l m) hM (by positivity) hδ hu
  have incl : {x : Fin n → Vec p | ∃ l m : Fin p, (n : ℝ) * δ ≤
      |∑ i, (cut τ (x i l) * cut τ (x i m) - ∫ y, cut τ (y l) * cut τ (y m) ∂μ)|} ⊆
      ⋃ lm ∈ (univ : Finset (Fin p × Fin p)),
        {x | (n : ℝ) * δ ≤ |∑ i, (g lm.1 lm.2 (x i) - ∫ z, g lm.1 lm.2 z ∂μ)|} := by
    intro x ⟨l, m, h⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_univ, exists_true_left, Prod.exists]
    exact ⟨l, m, h⟩
  calc _ ≤ _ := measureReal_mono incl
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _lm ∈ (univ : Finset (Fin p × Fin p)),
          2 * exp (-((n * δ / (8 * (2 * τ ^ 2))) * log (2 * τ ^ 2 * δ / M))) :=
        sum_le_sum fun lm _ => each lm.1 lm.2
    _ = _ := by simp; ring

end Section811
end OrdinaryWildThreeHalves
