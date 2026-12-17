import SelfNormalized.Section826GramRank
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart (radius_strict)

/-- Coordinate half-width of the numerator rectangle at scatter R and rank b. -/
def movingWidth (R : Matrix (Fin p) (Fin p) ℝ) (b : ℝ) (j : Fin p) : ℝ :=
  factorRadius (rankFactor R) b * √(R j j)

/-- At fixed second slot, the section of this event in the first slot
is a centered closed rectangle. -/
def movingCube (x : Rows n p) (b : ℝ) : Set (RankPlane p) :=
  {z | ∀ j, |planeNumerator z j| ≤ movingWidth (planeScatter x z) b j}

theorem sample_component_iff (x : Rows n p) (j : Fin p) {t : ℝ} (tn : 0 ≤ t) :
    |component x j| ≤ t ↔ |∑ i, x i j| ≤ t * columnNorm x j := by
  have nn : 0 ≤ columnNorm x j := Real.sqrt_nonneg _
  rcases nn.eq_or_lt with zero | pos
  · have sq : ∑ i, (x i j)^2 = 0 := by
      have s : columnNorm x j ^ 2 = ∑ i, (x i j)^2 :=
        Real.sq_sqrt (by positivity)
      rw [← zero, zero_pow (by decide)] at s
      exact s.symm
    have ez (i : Fin n) : x i j = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (fun k _ => sq_nonneg (x k j))).mp sq i (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp h
    simp [component, ez, ← zero, tn]
  rw [component, abs_div, abs_of_pos pos, div_le_iff₀ pos]

theorem radiusCDF_le_iff [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (diag : ∀ j, (A * A.transpose) j j = 1) {b t : ℝ}
    (bp : 0 < b) (bu : b < 1) (tn : 0 ≤ t) :
    radiusCDF A t ≤ b ↔ t ≤ factorRadius A b := by
  obtain ⟨_, rn, _, eq⟩ := gaussian_cube_level A diag (sub_pos.mpr bu) bp (by linarith)
  exact (show radiusCDF A t ≤ b ↔ radiusCDF A t ≤ radiusCDF A (factorRadius A b) by rw [eq]).trans
    ((radius_strict A diag).le_iff_le tn rn)

/-- Even a rank tie is described by the closed rectangle, including when
the scatter is singular or some coordinates are identically zero. -/
theorem rawRank_le_iff_movingCube [NeZero p] (x : Rows n p) (w : Fin n → ℝ)
    {b : ℝ} (bp : 0 < b) (bu : b < 1) :
    rawRank (weighted x w) ≤ b ↔ observedPlane x w ∈ movingCube x b := by
  let y := weighted (normalizedRows x) w
  let A := rankFactor (sampleScatter y)
  have diag : ∀ j, (A * A.transpose) j j = 1 := rankFactor_diag y
  have tn : 0 ≤ planeScore x (observedPlane x w) := norm_nonneg _
  have rn := (gaussian_cube_level A diag (sub_pos.mpr bu) bp (by linarith)).2.1
  rw [rawRank_observedPlane, planeRank, observed_sampleScatter, radiusCDF_le_iff A diag bp bu tn,
    observed_score, maximum_le_iff]
  simp only [movingCube, Set.mem_setOf_eq, movingWidth, observed_sampleScatter,
    sampleScatter_diag, observed_numerator, coordScore]
  exact forall_congr' fun j => sample_component_iff y j rn

theorem fittedRankCDF_movingCube [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {b : ℝ} (bp : 0 < b) (bu : b < 1) :
    fittedRankCDF ν x b = (runWeights ν n).real ((observedPlane x) ⁻¹' movingCube x b) := by
  unfold fittedRankCDF runWeights
  congr 1
  ext w
  exact rawRank_le_iff_movingCube x w bp bu

theorem rawRank_le_iff_sample [NeZero p] (x : Rows n p) {b : ℝ} (bp : 0 < b) (bu : b < 1) :
    rawRank x ≤ b ↔ ∀ j, |∑ i, normalizedRows x i j| ≤
      movingWidth (sampleScatter (normalizedRows x)) b j := by
  have eq (y : Rows n p) : weighted y (fun _ => 1) = y := by
    funext i j
    exact one_mul _
  simpa only [eq, movingCube, Set.mem_setOf_eq, observed_sampleScatter, observed_numerator] using
    rawRank_le_iff_movingCube x (fun _ => 1) bp bu

#print axioms rawRank_le_iff_movingCube
#print axioms fittedRankCDF_movingCube
#print axioms rawRank_le_iff_sample
end SelfNormalized.TwoRunBounds
end
