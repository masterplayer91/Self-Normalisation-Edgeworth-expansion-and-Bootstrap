import HD44.GaussianProjection
import HD44.RDensityEnergy
import HD44.ChartOrthants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}

open Matrix
open Uniform.Cubic (On extendI)
open scoped Matrix
open Winner (freq)
variable [NeZero n] [NeZero p] {s t θ : Vec p} {ι ν : Type} [Fintype ι] [Fintype ν]

namespace Gauss


theorem det_le_exp [DecidableEq ι] {A : Matrix ι ι ℝ} (pa : A.PosSemidef) :
    A.det ≤ exp (trace A) := by
  have tr : trace A = ∑ i,pa.1.eigenvalues i := by
    conv_lhs => rw [pa.1.spectral_theorem,trace_mul_cycle]
    simp [Matrix.trace]
  rw [pa.1.det_eq_prod_eigenvalues,tr,Real.exp_sum]
  apply Finset.prod_le_prod
  · exact fun i _ => pa.eigenvalues_nonneg i
  · exact fun i _ => (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

/-- A square factor of a positive minor, with a determinant estimate from the trace.
The estimate only uses an upper bound on the diagonal. -/
theorem square_factor [DecidableEq ι] {A : Matrix ι ι ℝ} (pa : A.PosSemidef)
    (surj : Function.Surjective A.mulVec) (diag : ∀ i,A i i ≤ 2) :
    ∃ R : Matrix ι ι ℝ, R * Rᵀ = A ∧ IsUnit R ∧ |R.det| ≤ (exp 1)^Fintype.card ι := by
  let R := pa.sqrt
  have eq : R * Rᵀ = A := by
    have s : Rᵀ = R := by
      simpa using (show Rᴴ = R from pa.posSemidef_sqrt.1)
    rw [s]
    exact pa.sqrt_mul_self
  refine ⟨R,eq,?_,?_⟩
  · apply mulVec_surjective_iff_isUnit.mp
    intro x
    obtain ⟨u,rfl⟩ := surj x
    exact ⟨Rᵀ *ᵥ u,by rw [mulVec_mulVec,eq]⟩
  · have t : trace A ≤ Fintype.card ι * (2:ℝ) := by
      rw [trace]
      simpa using sum_le_sum (s:=univ) (fun i _ => diag i)
    apply le_of_sq_le_sq _ (by positivity)
    have e : R.det^2 = A.det := by
      rw [←eq,det_mul,det_transpose,pow_two]
    rw [sq_abs,e,←Real.exp_nat_mul,←Real.exp_nat_mul]
    exact (det_le_exp pa).trans (exp_le_exp.mpr (by push_cast;linarith))

end Gauss
end HD44.Six.Counts.SparseRank.Tiles
