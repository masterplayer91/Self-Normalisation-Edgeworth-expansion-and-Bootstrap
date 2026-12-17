import HD44.RScoreDot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} {S : Set (Vec m)} {c B L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {θ : V → Directions m} {x : V} {vs : List V}

def major (θ : V → Directions m) (x : V) (vs : List V) (z : Space m) : ℝ :=
  1 + ∑ ws ∈ vs.sublists.toFinset, ∑ i : Fin 3,
    (|weight i z|^12 + |dot (row θ x ws i) z.2.2|^12)

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
