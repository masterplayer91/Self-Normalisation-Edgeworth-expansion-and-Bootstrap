import Mathlib.Analysis.Fourier.FourierTransformDeriv
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped FourierTransform ContDiff
open VectorFourier

variable {ι : Type*} [Fintype ι]

/-- Coordinate pairing for a finite set of scatter coordinates. -/
def coordPair (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)

theorem coordPair_apply (x t : ι → ℝ) : coordPair ι x t = ∑ i, x i * t i := by
  simp [coordPair, ContinuousLinearMap.sum_apply]

/-- The phase convention dual to synthesis, with the normalization
factor of the inverse transform left out. -/
def scatterTransform (f : (ι → ℝ) → ℂ) (t : ι → ℝ) : ℂ :=
  ∫ x, Complex.exp ((-(∑ i, x i * t i) : ℝ) * Complex.I) * f x

theorem scatterTransform_eq (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    scatterTransform f t =
      VectorFourier.fourierIntegral 𝐞 volume (coordPair ι).toLinearMap₂ f
        ((2 * π)⁻¹ • t) := by
  unfold scatterTransform VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  change _ = Complex.exp (↑(2 * π * -(coordPair ι x ((2 * π)⁻¹ • t))) * Complex.I) * f x
  rw [map_smul, smul_eq_mul, mul_neg, mul_inv_cancel_left₀ (by positivity), coordPair_apply]

theorem scatterTransform_le (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    ‖scatterTransform f t‖ ≤ ∫ x, ‖f x‖ := by
  rw [scatterTransform_eq]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem scatterTransform_coordinate {f : (ι → ℝ) → ℂ}
    (hf : ContDiff ℝ (n : ℕ∞) f)
    (hi : ∀ j : ℕ, j ≤ n → Integrable (iteratedFDeriv ℝ j f) volume)
    (i : ι) (t : ι → ℝ) :
    |t i|^n * ‖scatterTransform f t‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
  classical
  let L := coordPair ι
  let w := (2 * π)⁻¹ • t
  let v : ι → ℝ := Pi.single i 1
  have lv : L v w = (2 * π)⁻¹ * t i := by
    simp [v, L, w, coordPair_apply, Pi.single_apply]
  have vn : ‖v‖ = 1 := by
    unfold v
    rw [Pi.norm_single (G:=fun _ : ι => ℝ), norm_one]
  have fr := VectorFourier.fourierIntegral_iteratedFDeriv L (μ:=volume) hf
    (fun j hj => hi j (by exact_mod_cast hj)) (n:=n) le_rfl
  have bd := VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume L.toLinearMap₂
    (iteratedFDeriv ℝ n f) w
  rw [fr] at bd
  let F := VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₂ f
  have b := (fourierPowSMulRight (-L.flip) F w n).le_opNorm (fun _ => v)
  simp only [vn, Finset.prod_const_one, mul_one] at b
  refine le_trans ?_ (b.trans bd)
  rw [scatterTransform_eq]
  change |t i|^n * ‖F w‖ ≤ _
  simp [norm_smul, lv, abs_of_nonneg pi_nonneg, abs_mul, abs_of_pos pi_pos]
  rw [← mul_assoc, ← mul_pow, ← mul_inv_rev, mul_inv_cancel_left₀ (by positivity)]

theorem scatterTransform_decay {f : (ι → ℝ) → ℂ}
    (hf : ContDiff ℝ (n : ℕ∞) f)
    (hi : ∀ j : ℕ, j ≤ n → Integrable (iteratedFDeriv ℝ j f) volume)
    (lo : (∫ x, ‖f x‖) ≤ H)
    (top : (∫ x, ‖iteratedFDeriv ℝ n f x‖) ≤ H) (t : ι → ℝ) :
    ‖scatterTransform f t‖ * (1+‖t‖)^n ≤ 2^n * H := by
  by_cases small : ‖t‖ ≤ 1
  · rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖t‖ ≤ 2) n)
      ((scatterTransform_le f t).trans lo) (norm_nonneg _) (by positivity)
  have ex : ∃ i, ‖t‖ ≤ ‖t i‖ := by
    by_contra! neg
    exact lt_irrefl _ ((pi_norm_lt_iff (by linarith : 0 < ‖t‖)).mpr neg)
  obtain ⟨i, h⟩ := ex
  rw [Real.norm_eq_abs] at h
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+‖t‖ ≤ 2 * |t i|) n) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((scatterTransform_coordinate hf hi i t).trans top) (by positivity)

#print axioms scatterTransform_decay

end SelfNormalized.TwoRunBounds
end
