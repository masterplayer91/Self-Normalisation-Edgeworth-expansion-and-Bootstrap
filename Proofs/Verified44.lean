import HD44.XFinal

namespace HD44.Six.Counts.SparseRank
variable {η M κ K b ρ : ℝ}

example (ep : 0 < η) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    ObservedLowBounds η M κ K b ρ :=
  Pop.observed_low_bounds ep mn kp ku bp ru

example (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    SpatialFittedBounds η M κ K b ρ :=
  Tiles.fitted_low_frequency ep eu mn kp ku bp ru

example (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    HD44.Target η M κ K b ρ :=
  HD44.theorem_4_4_growing ep eu mn kp ku bp ru

#check Pop.uniform_paired
#check Pop.observed_low_bounds
#check Tiles.fitted_low_frequency
#check HD44.theorem_4_4_growing
#check HD44.two_run_coverage
#print axioms Pop.observed_low_bounds
#print axioms Tiles.fitted_low_frequency
#print axioms HD44.theorem_4_4_growing
#print axioms HD44.two_run_coverage

end HD44.Six.Counts.SparseRank
