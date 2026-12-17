import HD44.RBlockDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p n : ℕ} [NeZero p] [NeZero n] {I : Finset (Fin p)} {b M κ : ℝ}
variable {D : Rows p p} {P : RowLaw p}

def rescaled (n : ℕ) (D : Rows p p) : Rows p p := √((p:ℝ)/(n:ℝ)) • D

end HD44.Six.Counts.SparseRank.TrialPoly
