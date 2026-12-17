import HD44.WBaseDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}

namespace Gauss
variable {ι ν : Type} [Fintype ι] [Fintype ν]

/-- The Fourier-side energy only depends on the covariance matrix. -/
theorem frequency_energy (A : Matrix ι ν ℝ) (v : ι → ℝ) :
    (∑ l,(∑ j, A j l * v j)^2) = v ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by
  rw [←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
  simp only [mulVec,dotProduct,transpose_apply,pow_two]

theorem frequency_normalization [DecidableEq ι] {R : Matrix ι ι ℝ} {A : Matrix ι ν ℝ}
    (ru : IsUnit R) (eq : R * Rᵀ = A * Aᵀ) :
    Integrable (fun v : ι → ℝ => exp (-(∑ l,(∑ j,A j l * v j)^2)/2)) ∧
    |R.det| * (√(2*Real.pi))^Fintype.card ι *
      (∫ v : ι → ℝ,exp (-(∑ l,(∑ j,A j l * v j)^2)/2)) = (2*Real.pi)^Fintype.card ι := by
  let e := fun v : ι → ℝ => ∑ l,(∑ j,A j l * v j)^2
  have dr : IsUnit Rᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp ru
  have ri : IsUnit (Rᵀ)⁻¹ := (isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ dr)
  have en (z : ι → ℝ) : e ((Rᵀ)⁻¹ *ᵥ z) = ∑ i,z i^2 := by
    unfold e
    rw [frequency_energy,←eq,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,
      mulVec_mulVec,mul_nonsing_inv _ dr,one_mulVec]
    simp only [dotProduct,pow_two]
  refine ⟨weight_integrable ri en,?_⟩
  have t := transported ri en MeasurableSet.univ
  simp only [setIntegral_univ,Set.mem_univ,Set.setOf_true,measureReal_univ_eq_one,mul_one] at t
  have f : |R.det| * |(Rᵀ)⁻¹.det| = 1 := by
    rw [mul_comm,←abs_mul,←det_transpose R,det_nonsing_inv_mul_det _ dr,abs_one]
  rw [t,mul_mul_mul_comm,f,one_mul,←mul_pow,Real.mul_self_sqrt (by positivity)]

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
