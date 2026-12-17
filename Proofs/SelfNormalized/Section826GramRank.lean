import SelfNormalized.Section826GramFactor
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)

/-- Dividing all rows by the same square root preserves the fallback as well
as the regular branch, even when a column vanishes. -/
theorem rawRank_normalized [NeZero p] (x : Rows n p) :
    rawRank (normalizedRows x) = rawRank x := by
  classical
  by_cases z : n = 0
  · subst n
    rw [show normalizedRows x = x by funext i; exact Fin.elim0 i]
  have nz : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero z)).ne'
  have col (j : Fin p) : columnNorm (normalizedRows x) j = columnNorm x j / √(n:ℝ) := by
    simp only [columnNorm, normalizedRows, div_pow, ← Finset.sum_div,
      Real.sqrt_div (by positivity : 0 ≤ ∑ i, (x i j)^2), Real.sqrt_sq (Real.sqrt_nonneg _)]
  have comp (j : Fin p) : component (normalizedRows x) j = component x j := by
    rw [component, component, col]
    simp only [normalizedRows, ← Finset.sum_div, div_div_div_cancel_right₀ nz]
  have score : maximum .absolute (normalizedRows x) = maximum .absolute x := by
    simp only [maximum, comp]
  have eq (y : Fin n → ℝ) (j : Fin p) :
      (∑ i, y i * normalizedRows x i j) / columnNorm (normalizedRows x) j =
      (∑ i, y i * x i j) / columnNorm x j := by
    rw [col]
    simp only [normalizedRows, ← mul_div_assoc, ← Finset.sum_div, div_div_div_cancel_right₀ nz]
  have zero : (∃ j, columnNorm (normalizedRows x) j = 0) ↔ ∃ j, columnNorm x j = 0 := by
    simp only [col, div_eq_zero_iff, nz, or_false]
  unfold rawRank
  rw [score]
  simp only [cubeRank, zero, eq]

def planeScore (x : Rows n p) (z : RankPlane p) : ℝ :=
  ‖fun j => planeNumerator z j / √(planeScatter x z j j)‖

def planeRank (x : Rows n p) (z : RankPlane p) : ℝ :=
  radiusCDF (rankFactor (planeScatter x z)) (planeScore x z)

theorem observed_sampleScatter (x : Rows n p) (w : Fin n → ℝ) :
    planeScatter x (observedPlane x w) = sampleScatter (weighted (normalizedRows x) w) := by
  ext j k
  exact observed_scatter x w j k

theorem observed_score [NeZero p] (x : Rows n p) (w : Fin n → ℝ) :
    planeScore x (observedPlane x w) = maximum .absolute (weighted (normalizedRows x) w) := by
  apply le_antisymm
  · rw [planeScore, pi_norm_le_iff_of_nonempty]
    intro j
    rw [Real.norm_eq_abs, observed_numerator, observed_sampleScatter, sampleScatter_diag]
    exact (maximum_le_iff .absolute (weighted (normalizedRows x) w) _).mp le_rfl j
  rw [maximum_le_iff]
  intro j
  have h := norm_le_pi_norm
    (fun k => planeNumerator (observedPlane x w) k / √(planeScatter x (observedPlane x w) k k)) j
  rw [Real.norm_eq_abs, observed_numerator, observed_sampleScatter, sampleScatter_diag] at h
  rw [planeScore, observed_sampleScatter]
  exact h

/-- Exact factorization of Algorithm 6's recomputed rank through the two
slots. This holds pointwise for every vector of weights, including zero. -/
theorem rawRank_observedPlane [NeZero p] (x : Rows n p) (w : Fin n → ℝ) :
    rawRank (weighted x w) = planeRank x (observedPlane x w) := by
  have eq : normalizedRows (weighted x w) = weighted (normalizedRows x) w := by
    funext i j
    exact mul_div_assoc _ _ _
  rw [← rawRank_normalized, eq, rawRank, cubeRank_factor, planeRank, observed_score,
    observed_sampleScatter]

theorem rawRank_eq_of_observedPlane_eq [NeZero p] (x : Rows n p) {w v : Fin n → ℝ}
    (h : observedPlane x w = observedPlane x v) :
    rawRank (weighted x w) = rawRank (weighted x v) := by
  rw [rawRank_observedPlane, rawRank_observedPlane, h]

theorem fittedRankCDF_plane [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) (b : ℝ) :
    fittedRankCDF ν x b = (runWeights ν n).real {w | planeRank x (observedPlane x w) ≤ b} := by
  simp only [fittedRankCDF, runWeights, rawRank_observedPlane]

#print axioms rawRank_observedPlane
#print axioms fittedRankCDF_plane
end SelfNormalized.TwoRunBounds
end
