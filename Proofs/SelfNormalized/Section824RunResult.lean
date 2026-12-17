import SelfNormalized.Section824RunDifference
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.Specification (liftGap)
variable {b ρ δ : ℝ}

/-- High-frequency part of the fourth interpolation remainder on the
linear and quadratic slots. For every fixed polynomial cutoff it costs
any prescribed inverse power, already summed over all omitted subsets.
The exceptional event covers the whole interpolation interval for both
multiplier measures simultaneously. -/
theorem four_difference_design [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (dp : 0 < δ) (m r : ℕ) :
    let J := degreeSlots p 1
    let K := degreeSlots p 2
    let Y := rawFeature p 4
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ n : ℕ, 2 ≤ n →
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ∃ ν : ProbabilityMeasure ℝ, (ν = runOneLaw ∨ ν = runTwoLaw) ∧
          ∃ α ∈ Icc (0:ℝ) 1, C/(n:ℝ)^r <
            ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
              ∫ z in planeWindow J K n m α δ, ‖pathDifferences ν Y x J K D z *
                planeTransform ν α Y x D J K z‖} ≤ L/(n:ℝ)^(r+4) := by
  intro J K Y
  obtain ⟨C,L,cp,lp,price⟩ := linear_quadratic_remainder P gap bp ru dp m 4 (r+4)
  refine ⟨C,L,cp,lp,?_⟩
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  refine le_trans (measureReal_mono ?_) (price n)
  rintro x ⟨ν,law,α,ha,fail⟩ good
  exact not_lt_of_ge (four_difference_tail Y x J K m r hn cp.le good law ha) fail

#print axioms four_difference_design

end SelfNormalized.TwoRunBounds
end
