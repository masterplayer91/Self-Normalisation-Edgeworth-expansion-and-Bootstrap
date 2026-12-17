/-
  §8.11, Lemma 8.11.1: the real part of the shifted transform.

  `multiplier_mgf`: for the bounded wild multiplier (mean 0, variance 1, `|W| ≤ B`),
  `E exp(Σ tᵢ Wᵢ) ≤ exp(Σ tᵢ²/2 + (2/9) B³ Σ |tᵢ|³)` when every `|tᵢ| B ≤ 1`. With
  `tᵢ = aᵀFᵢ/√n` this is the factor `exp{aᵀ R_J a/2 + C k}` of Lemma 8.11.1 once the fitted Gram
  form is within `O(1)` of `R_J` on `‖a‖² ≲ k`, which the moderate-row Gram event supplies.
-/
import SelfNormalized.Section811Gram

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- One multiplier: `E e^{tW} ≤ exp(t²/2 + (2/9)|t|³B³)` for `|t| B ≤ 1`. -/
theorem multiplier_row_mgf (ν : ProbabilityMeasure ℝ) {B t : ℝ} (weights : weightClass ν B)
    (ht : |t| * B ≤ 1) :
    (∫ w, exp (t * w) ∂(ν : Measure ℝ)) ≤ exp (t ^ 2 / 2 + 2 / 9 * |t| ^ 3 * B ^ 3) := by
  set μ : Measure ℝ := (ν : Measure ℝ)
  obtain ⟨mean, var, bd⟩ := weights
  have B0 : 0 ≤ B := by
    by_contra hB
    push_neg at hB
    have : ∀ᵐ w ∂μ, False := bd.mono fun w hw => by linarith [abs_nonneg w]
    have h0 : μ = 0 := by simpa using this
    have h1 := measure_univ (μ := μ)
    rw [h0] at h1; simp at h1
  have wi : Integrable (fun w : ℝ => w) μ :=
    (integrable_const B).mono' measurable_id.aestronglyMeasurable
      (bd.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw)
  have w2i : Integrable (fun w : ℝ => w ^ 2) μ :=
    (integrable_const (B ^ 2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable
      (bd.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
  have ei : Integrable (fun w : ℝ => exp (t * w)) μ :=
    (integrable_const (exp (|t| * B))).mono' ((measurable_const.mul measurable_id).exp.aestronglyMeasurable)
      (bd.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        apply exp_le_exp.mpr
        calc t * w ≤ |t * w| := le_abs_self _
          _ = |t| * |w| := abs_mul _ _
          _ ≤ |t| * B := mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have pt : ∀ᵐ w ∂μ, exp (t * w) ≤ 1 + t * w + t ^ 2 / 2 * w ^ 2 + 2 / 9 * |t| ^ 3 * B ^ 3 := by
    refine bd.mono fun w hw => ?_
    have hx : |t * w| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ht
    have eb := Real.exp_bound hx (n := 3) (by norm_num)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at eb
    norm_num at eb
    have h3 : |t * w| ^ 3 ≤ |t| ^ 3 * B ^ 3 := by
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity)
    have := (abs_le.mp eb).2
    nlinarith [h3]
  have rhs_i : Integrable (fun w : ℝ => 1 + t * w + t ^ 2 / 2 * w ^ 2 + 2 / 9 * |t| ^ 3 * B ^ 3) μ :=
    (((integrable_const 1).add (wi.const_mul t)).add (w2i.const_mul _)).add (integrable_const _)
  calc (∫ w, exp (t * w) ∂μ) ≤ ∫ w, (1 + t * w + t ^ 2 / 2 * w ^ 2 + 2 / 9 * |t| ^ 3 * B ^ 3) ∂μ :=
        integral_mono_ae ei rhs_i pt
    _ = 1 + t ^ 2 / 2 + 2 / 9 * |t| ^ 3 * B ^ 3 := by
        have i1 : Integrable (fun w : ℝ => 1 + t * w) μ := (integrable_const 1).add (wi.const_mul t)
        have i2 : Integrable (fun w : ℝ => 1 + t * w + t ^ 2 / 2 * w ^ 2) μ :=
          i1.add (w2i.const_mul _)
        rw [integral_add i2 (integrable_const _), integral_add i1 (w2i.const_mul _),
          integral_add (integrable_const 1) (wi.const_mul t), integral_const_mul,
          integral_const_mul, mean, var]
        simp
    _ ≤ exp (t ^ 2 / 2 + 2 / 9 * |t| ^ 3 * B ^ 3) := by
        linarith [add_one_le_exp (t ^ 2 / 2 + 2 / 9 * |t| ^ 3 * B ^ 3)]

/-- **The real factor of the shifted multiplier transform.** -/
theorem multiplier_mgf (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) {n : ℕ}
    (t : Vec n) (ht : ∀ i, |t i| * B ≤ 1) :
    (∫ w, exp (∑ i, t i * w i) ∂sample ν n) ≤
      exp (∑ i, t i ^ 2 / 2 + 2 / 9 * B ^ 3 * ∑ i, |t i| ^ 3) := by
  have e : (fun w : Fin n → ℝ => exp (∑ i, t i * w i)) = fun w => ∏ i, exp (t i * w i) := by
    funext w; rw [exp_sum]
  rw [e, sample_prod_integral ν (fun i w => exp (t i * w))]
  calc (∏ i, ∫ w, exp (t i * w) ∂(ν : Measure ℝ)) ≤
        ∏ i, exp (t i ^ 2 / 2 + 2 / 9 * |t i| ^ 3 * B ^ 3) :=
      prod_le_prod (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
        fun i _ => multiplier_row_mgf ν weights (ht i)
    _ = _ := by
      rw [← exp_sum, sum_add_distrib, mul_sum]
      congr 2; refine sum_congr rfl fun i _ => by ring

end Section811
end OrdinaryWildThreeHalves
