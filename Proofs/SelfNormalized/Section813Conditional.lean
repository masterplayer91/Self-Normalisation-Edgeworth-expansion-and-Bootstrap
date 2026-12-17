/-
  §8.13, Lemma 8.13.2, (W11): conditional moments of a half-average under the tilted multiplier.

  Given the parent, the rows `A_d = W_d z_d` are independent but not identically distributed
  (each multiplier carries its own tilt `exp(s W_d z_dh/√n)`). For bounded row statistics
  `g_d(W_d)` (e.g. `W_d² z_di z_dj`) with conditional means `m_d`:
  * `pi_single`, `pi_pair`: one- and two-coordinate integrals under `Measure.pi`;
  * `half_average_second_moment`: the exact identity
    `E((1/n)Σ g_d - R)² = (1/n²) Σ Var_d + ((1/n)Σ m_d - R)²`;
  * `conditional_cov_square` ((W11), first line): with targets `c_d` (the untilted value,
    so `(1/n)Σ c_d - R = δ_ij(z)`) and tilt drifts `|m_d - c_d| ≤ e_d`,
    `E|δ_ij(A)|² ≤ (1/n²)Σ E g_d² + 2 δ_ij(z)² + 2 ((1/n)Σ e_d)²`;
  * `drift_cauchy_schwarz`: `((1/n)Σ e_d)² ≤ (1/n)Σ e_d²`, which with
    `e_d = (|s|/√n)|Cov(W²,W)| |z_di z_dj z_dh| + O(L/n)(…)` gives the `(L/n)|z_iz_jz_h|²` term.
-/
import SelfNormalized.Section811Gram
import SelfNormalized.Section813Transport

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

variable {n : ℕ} (μ : Fin n → Measure ℝ) [∀ d, IsProbabilityMeasure (μ d)]

theorem pi_prod_integral (F : Fin n → ℝ → ℝ) :
    (∫ w, ∏ i, F i (w i) ∂Measure.pi μ) = ∏ i, ∫ y, F i y ∂μ i := by
  let ms : ∀ i : Fin n, MeasureSpace ℝ := fun i => ⟨μ i⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ) F ms
    (fun i => inferInstanceAs (SigmaFinite (μ i)))

theorem pi_single (d : Fin n) (φ : ℝ → ℝ) :
    (∫ w, φ (w d) ∂Measure.pi μ) = ∫ y, φ y ∂μ d := by
  have h := pi_prod_integral μ (fun i => if i = d then φ else fun _ => 1)
  have l : ∀ w : Fin n → ℝ, ∏ i, (if i = d then φ else fun _ => (1 : ℝ)) (w i) = φ (w d) := by
    intro w
    rw [Finset.prod_eq_single d (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have r : ∏ i, ∫ y, (if i = d then φ else fun _ => (1 : ℝ)) y ∂μ i = ∫ y, φ y ∂μ d := by
    rw [Finset.prod_eq_single d (fun i _ hi => by simp [hi]) (by simp)]
    simp
  simp only [l, r] at h
  exact h

theorem pi_pair {d e : Fin n} (hde : d ≠ e) (g h : ℝ → ℝ) :
    (∫ w, g (w d) * h (w e) ∂Measure.pi μ) = (∫ y, g y ∂μ d) * ∫ y, h y ∂μ e := by
  let F : Fin n → ℝ → ℝ := fun i x => (if i = d then g x else 1) * (if i = e then h x else 1)
  have hp := pi_prod_integral μ F
  have l : ∀ w : Fin n → ℝ, ∏ i, F i (w i) = g (w d) * h (w e) := by
    intro w
    simp only [F, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' univ d (fun i => g (w i)), Finset.prod_ite_eq' univ e (fun i => h (w i))]
    simp
  have r : ∏ i, ∫ y, F i y ∂μ i = (∫ y, g y ∂μ d) * ∫ y, h y ∂μ e := by
    have : ∀ i, ∫ y, F i y ∂μ i =
        (if i = d then ∫ y, g y ∂μ d else 1) * (if i = e then ∫ y, h y ∂μ e else 1) := by
      intro i
      by_cases hd : i = d
      · subst hd; simp [F, hde]
      · by_cases he : i = e
        · subst he; simp [F, hd]
        · simp [F, hd, he]
    simp only [this, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' univ d (fun _ => ∫ y, g y ∂μ d),
      Finset.prod_ite_eq' univ e (fun _ => ∫ y, h y ∂μ e)]
    simp
  simp only [l, r] at hp
  exact hp

/-- **Exact second moment of a half-average of independent non-identical rows.** -/
theorem half_average_second_moment (g : Fin n → ℝ → ℝ) (gm : ∀ d, Measurable (g d)) {Gb : ℝ}
    (gb : ∀ d x, |g d x| ≤ Gb) (R : ℝ) (hn : 0 < n) :
    (∫ w, ((1 / n : ℝ) * ∑ d, g d (w d) - R) ^ 2 ∂Measure.pi μ) =
      (1 / n : ℝ) ^ 2 * ∑ d, ∫ y, (g d y - ∫ x, g d x ∂μ d) ^ 2 ∂μ d +
        ((1 / n : ℝ) * ∑ d, ∫ x, g d x ∂μ d - R) ^ 2 := by
  set m : Fin n → ℝ := fun d => ∫ x, g d x ∂μ d
  set κ := (1 / n : ℝ) * ∑ d, m d - R
  set U : Fin n → ℝ → ℝ := fun d x => g d x - m d
  have Um : ∀ d, Measurable (U d) := fun d => (gm d).sub_const _
  have hmb : ∀ d, |m d| ≤ Gb := fun d => by
    calc |m d| ≤ ∫ x, |g d x| ∂μ d := abs_integral_le_integral_abs
      _ ≤ ∫ _x, Gb ∂μ d := integral_mono (Section811.integrable_of_bound' (gm d).abs Gb
            (fun x => by rw [abs_abs]; exact gb d x)) (integrable_const _) (fun x => gb d x)
      _ = Gb := by simp
  have Ub : ∀ d x, |U d x| ≤ 2 * Gb := fun d x => by
    calc |U d x| ≤ |g d x| + |m d| := abs_sub _ _
      _ ≤ _ := by linarith [gb d x, hmb d]
  have Uint : ∀ d, ∫ x, U d x ∂μ d = 0 := fun d => by
    simp only [U]
    rw [integral_sub (Section811.integrable_of_bound' (gm d) Gb (gb d)) (integrable_const _)]
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, m, sub_self]
  -- integrability on the product
  have coordm : ∀ d, Measurable (fun w : Fin n → ℝ => U d (w d)) :=
    fun d => (Um d).comp (measurable_pi_apply d)
  have intU : ∀ d, Integrable (fun w : Fin n → ℝ => U d (w d)) (Measure.pi μ) :=
    fun d => Section811.integrable_of_bound' (coordm d) (2 * Gb) (fun w => Ub d (w d))
  have intUU : ∀ d e, Integrable (fun w : Fin n → ℝ => U d (w d) * U e (w e)) (Measure.pi μ) :=
    fun d e => Section811.integrable_of_bound' ((coordm d).mul (coordm e)) (2 * Gb * (2 * Gb)) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (Ub d _) (Ub e _) (abs_nonneg _) ((abs_nonneg _).trans (Ub d (w d))))
  have rewrite : ∀ w : Fin n → ℝ, ((1 / n : ℝ) * ∑ d, g d (w d) - R) ^ 2 =
      (1 / n : ℝ) ^ 2 * ∑ d, ∑ e, U d (w d) * U e (w e) +
        2 * κ * ((1 / n : ℝ) * ∑ d, U d (w d)) + κ ^ 2 := by
    intro w
    have : (1 / n : ℝ) * ∑ d, g d (w d) - R = (1 / n : ℝ) * ∑ d, U d (w d) + κ := by
      simp only [U, κ, Finset.sum_sub_distrib]; ring
    rw [this, ← Finset.sum_mul_sum]; ring
  simp_rw [rewrite]
  have i1 : Integrable (fun w : Fin n → ℝ => (1 / n : ℝ) ^ 2 * ∑ d, ∑ e, U d (w d) * U e (w e))
      (Measure.pi μ) :=
    (integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun e _ => intUU d e).const_mul _
  have i2 : Integrable (fun w : Fin n → ℝ => 2 * κ * ((1 / n : ℝ) * ∑ d, U d (w d)))
      (Measure.pi μ) :=
    ((integrable_finset_sum _ fun d _ => intU d).const_mul _).const_mul _
  have i12 : Integrable (fun w : Fin n → ℝ => (1 / n : ℝ) ^ 2 * ∑ d, ∑ e, U d (w d) * U e (w e) +
      2 * κ * ((1 / n : ℝ) * ∑ d, U d (w d))) (Measure.pi μ) := i1.add i2
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun d _ => intU d),
    integral_finset_sum _ (fun d _ => integrable_finset_sum _ fun e _ => intUU d e)]
  have single : ∀ d, ∫ w, U d (w d) ∂Measure.pi μ = 0 := fun d => by
    rw [pi_single μ d (U d)]; exact Uint d
  have cross : ∀ d e, ∫ w, U d (w d) * U e (w e) ∂Measure.pi μ =
      if d = e then ∫ y, (g d y - m d) ^ 2 ∂μ d else 0 := by
    intro d e
    by_cases hde : d = e
    · subst hde
      simp only [if_true]
      rw [pi_single μ d (fun y => U d y * U d y)]
      congr 1; funext y; simp [U, sq]
    · rw [if_neg hde, pi_pair μ hde (U d) (U e), Uint d, zero_mul]
  simp only [single, cross, Finset.sum_const_zero, mul_zero, add_zero, integral_const,
    measureReal_univ_eq_one, smul_eq_mul, one_mul]
  congr 2
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finset_sum _ (fun e _ => intUU d e)]
  simp only [cross]
  rw [Finset.sum_ite_eq]; simp [m]

/-- **(W11), first line.** -/
theorem conditional_cov_square (g : Fin n → ℝ → ℝ) (gm : ∀ d, Measurable (g d)) {Gb : ℝ}
    (gb : ∀ d x, |g d x| ≤ Gb) (R : ℝ) (hn : 0 < n) (c e : Fin n → ℝ)
    (drift : ∀ d, |∫ x, g d x ∂μ d - c d| ≤ e d) :
    (∫ w, ((1 / n : ℝ) * ∑ d, g d (w d) - R) ^ 2 ∂Measure.pi μ) ≤
      (1 / n : ℝ) ^ 2 * ∑ d, ∫ y, g d y ^ 2 ∂μ d + 2 * ((1 / n : ℝ) * ∑ d, c d - R) ^ 2 +
        2 * ((1 / n : ℝ) * ∑ d, e d) ^ 2 := by
  rw [half_average_second_moment μ g gm gb R hn]
  have var_le : ∀ d, ∫ y, (g d y - ∫ x, g d x ∂μ d) ^ 2 ∂μ d ≤ ∫ y, g d y ^ 2 ∂μ d := by
    intro d
    have hi : Integrable (g d) (μ d) := Section811.integrable_of_bound' (gm d) Gb (gb d)
    have hm : MemLp (g d) 2 (μ d) := memLp_of_bounded (a := -Gb) (b := Gb)
      (ae_of_all _ fun x => abs_le.mp (gb d x)) (gm d).aestronglyMeasurable 2
    have := ProbabilityTheory.variance_le_expectation_sq (μ := μ d) (X := g d)
      (gm d).aestronglyMeasurable
    rw [ProbabilityTheory.variance_eq_integral (gm d).aemeasurable] at this
    exact this
  have mean : |(1 / n : ℝ) * ∑ d, ∫ x, g d x ∂μ d - ((1 / n : ℝ) * ∑ d, c d)| ≤
      (1 / n : ℝ) * ∑ d, e d := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun d _ => drift d)) (by positivity)
  have e0 : 0 ≤ (1 / n : ℝ) * ∑ d, e d := (abs_nonneg _).trans mean
  set A := (1 / n : ℝ) * ∑ d, ∫ x, g d x ∂μ d
  set B := (1 / n : ℝ) * ∑ d, c d
  set E := (1 / n : ℝ) * ∑ d, e d
  have sq : (A - R) ^ 2 ≤ 2 * (B - R) ^ 2 + 2 * E ^ 2 := by
    have h1 : (A - B) ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) mean 2
    nlinarith [sq_nonneg (A - B - (B - R))]
  have vs := Finset.sum_le_sum fun d (_ : d ∈ univ) => var_le d
  have := mul_le_mul_of_nonneg_left vs (sq_nonneg (1 / n : ℝ))
  linarith

/-- Jensen for the drift average. -/
theorem drift_cauchy_schwarz (e : Fin n → ℝ) (hn : 0 < n) :
    ((1 / n : ℝ) * ∑ d, e d) ^ 2 ≤ (1 / n : ℝ) * ∑ d, e d ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := e)
  simp only [card_univ, Fintype.card_fin] at cs
  rw [mul_pow, div_pow, one_pow]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc (∑ d, e d) ^ 2 ≤ n * ∑ d, e d ^ 2 := cs
    _ = 1 / n * (∑ d, e d ^ 2) * n ^ 2 := by field_simp; ring

end Section813
end OrdinaryWildThreeHalves
