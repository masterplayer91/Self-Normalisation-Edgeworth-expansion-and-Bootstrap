import SelfNormalized.Section826GramSlots
import ActualCubeCritical
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open OrdinaryWildThreeHalves (factor_law_eq_of_gram measurable_factor)
open WildCountSupport.PopulationAssembly (standardArray)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)

/-- Rescale scatter entrywise. The probability calculation uses the identity
factor if any diagonal vanishes, as prescribed by the experiment. -/
def scaleScatter (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => R j k / (√(R j j) * √(R k k))

def rankFactor (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := by
  classical
  exact if ∃ j, √(R j j) = 0 then 1
    else if h : (scaleScatter R).PosSemidef then h.sqrt else 1

def sampleScatter (x : Rows n p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (scatterEntry x)

def sampleFactor (x : Rows n p) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun j i => x i j / columnNorm x j

theorem sampleScatter_diag (x : Rows n p) (j : Fin p) :
    √(sampleScatter x j j) = columnNorm x j := by
  simp [sampleScatter, scatterEntry, columnNorm, sq]

theorem sampleFactor_gram (x : Rows n p) :
    sampleFactor x * (sampleFactor x).transpose = scaleScatter (sampleScatter x) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleFactor, scaleScatter,
    Matrix.of_apply, sampleScatter_diag, div_mul_div_comm, ← Finset.sum_div]
  rfl

open scoped ComplexOrder in
theorem scaleScatter_psd (x : Rows n p) : (scaleScatter (sampleScatter x)).PosSemidef := by
  rw [← sampleFactor_gram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem rankFactor_gram {R : Matrix (Fin p) (Fin p) ℝ}
    (nz : ¬ ∃ j, √(R j j) = 0) (ps : (scaleScatter R).PosSemidef) :
    rankFactor R * (rankFactor R).transpose = scaleScatter R := by
  classical
  rw [rankFactor, if_neg nz, dif_pos ps]
  have symm : ps.sqrt.transpose = ps.sqrt := ps.posSemidef_sqrt.1
  rw [symm, ps.sqrt_mul_self]

theorem rankFactor_diag (x : Rows n p) (j : Fin p) :
    (rankFactor (sampleScatter x) * (rankFactor (sampleScatter x)).transpose) j j = 1 := by
  classical
  by_cases hz : ∃ i, √(sampleScatter x i i) = 0
  · simp [rankFactor, hz]
  rw [rankFactor_gram hz (scaleScatter_psd x)]
  have nn : 0 ≤ sampleScatter x j j := by
    simp only [sampleScatter, Matrix.of_apply, scatterEntry]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have nz : sampleScatter x j j ≠ 0 := by
    intro h
    exact hz ⟨j, by rw [h, Real.sqrt_zero]⟩
  rw [scaleScatter, Matrix.of_apply, Real.mul_self_sqrt nn, div_self nz]

theorem sampleFactor_apply (x : Rows n p) (z : Fin n → ℝ) (j : Fin p) :
    (sampleFactor x).mulVec z j = (∑ i, z i * x i j) / columnNorm x j := by
  simp only [Matrix.mulVec, dotProduct, sampleFactor, Matrix.of_apply, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The square Gaussian factor yields exactly the implemented cube mass.
The factor-law comparison also covers singular correlations. -/
theorem cubeRank_factor [NeZero p] (x : Rows n p) (t : ℝ) :
    cubeRank x t = radiusCDF (rankFactor (sampleScatter x)) t := by
  classical
  by_cases zero : ∃ j, columnNorm x j = 0
  · have hz : ∃ j, √(sampleScatter x j j) = 0 := by simpa only [sampleScatter_diag] using zero
    rw [rankFactor, if_pos hz, cubeRank, if_pos zero]
    simp only [radiusCDF, Matrix.one_mulVec, pi_norm_le_iff_of_nonempty, Real.norm_eq_abs]
    rfl
  have nz : ¬ ∃ j, √(sampleScatter x j j) = 0 := by simpa only [sampleScatter_diag] using zero
  let F := rankFactor (sampleScatter x)
  have fac : sampleFactor x * (sampleFactor x).transpose = F * F.transpose :=
    (sampleFactor_gram x).trans (rankFactor_gram nz (scaleScatter_psd x)).symm
  let T := {u : Fin p → ℝ | ‖u‖ ≤ t}
  have tm : MeasurableSet T := measurableSet_le measurable_id.norm measurable_const
  have eq := congrArg (fun Q : Measure (Fin p → ℝ) => Q.real T)
    (factor_law_eq_of_gram _ _ fac)
  dsimp only at eq
  rw [map_measureReal_apply (measurable_factor _) tm, map_measureReal_apply (measurable_factor _) tm] at eq
  refine Eq.trans ?_ eq
  rw [cubeRank, if_neg zero]
  simp only [T, Set.preimage_setOf_eq, pi_norm_le_iff_of_nonempty, Real.norm_eq_abs,
    sampleFactor_apply]
  rfl

#print axioms cubeRank_factor
end SelfNormalized.TwoRunBounds
end
