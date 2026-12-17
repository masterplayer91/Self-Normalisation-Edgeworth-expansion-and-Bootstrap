import HD44.XHCauchy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

def qMark (S : Finset ι) (c : ℂ) (L : ι → ℂ) (Q : ι → ι → ℂ) (z : ι → ℂ) :=
  c + (∑ i ∈ S,z i * L i) + ∑ i ∈ S, ∑ j ∈ S,z i * z j * Q i j

end HD44.Six.Counts.SparseRank.Pop
