import SelfNormalized.Section826WeightDerivative
import Mathlib.Analysis.Fourier.Inversion
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open scoped FourierTransform RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

theorem scatterTransform_fourier (f : (ι → ℝ) → ℂ) (t : ι → ℝ) :
    𝓕 (f ∘ (EuclideanSpace.measurableEquiv ι)) ((EuclideanSpace.measurableEquiv ι).symm t)
      = scatterTransform f ((2 * π) • t) := by
  have h := (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
  rw [Real.fourierIntegral_eq', ← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  unfold scatterTransform
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, smul_eq_mul, Pi.smul_apply]
  congr 3
  simp [PiLp.inner_apply, EuclideanSpace.measurableEquiv, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

/-- Fourier inversion in the actual coordinate system and phase convention
used in the conditional trials. -/
theorem scatterTransform_inverse {f : (ι → ℝ) → ℂ}
    (hc : Continuous f) (hi : Integrable f volume) (ht : Integrable (scatterTransform f) volume)
    (y : ι → ℝ) :
    (↑(((2 * π)^Fintype.card ι)⁻¹) : ℂ) *
      (∫ t, scatterTransform f t * Complex.exp (↑(∑ i, t i * y i) * Complex.I)) = f y := by
  let e := EuclideanSpace.measurableEquiv ι
  let u := f ∘ e
  have h := EuclideanSpace.volume_preserving_measurableEquiv ι
  have h' := (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
  have cu : Continuous u := by
    refine hc.comp ?_
    change Continuous (fun x : EuclideanSpace ℝ ι => fun i => x i)
    fun_prop
  have iu : Integrable u volume := (h.integrable_comp_emb e.measurableEmbedding).mpr hi
  have it : Integrable (𝓕 u) volume := by
    rw [← h'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [Function.comp_def, show ∀ t, 𝓕 u ((EuclideanSpace.measurableEquiv ι).symm t)
      = scatterTransform f ((2 * π) • t) from scatterTransform_fourier f]
    exact ht.comp_smul (by positivity)
  have inv := congrFun (cu.fourier_inversion iu it) (e.symm y)
  rw [Real.fourierIntegralInv_eq', ← h'.integral_comp (MeasurableEquiv.measurableEmbedding _)] at inv
  let G := fun t : ι → ℝ => scatterTransform f t * Complex.exp (↑(∑ i, t i * y i) * Complex.I)
  have scale := Measure.integral_comp_smul_of_nonneg volume G (2*π) (hR:=by positivity)
  rw [Module.finrank_pi, Complex.real_smul] at scale
  refine scale.symm.trans (Eq.trans ?_ inv)
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [G, Function.comp_apply, u, e]
  rw [smul_eq_mul, mul_comm, scatterTransform_fourier]
  congr 3
  simp [PiLp.inner_apply, EuclideanSpace.measurableEquiv, e, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

#print axioms scatterTransform_inverse

end SelfNormalized.TwoRunBounds
end
