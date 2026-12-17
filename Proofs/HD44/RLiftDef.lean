import HD44.GaussianRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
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
variable {x y : Vec p}

/-- A linear right inverse on one coordinate minor with cost weighted by column norms. -/
structure Controlled (D : Rows m p) (I : Finset (Fin p)) (b : ℝ) where
  map : Vec p →L[ℝ] Vec m
  right : ∀ x j, j ∈ I → col D j (map x) = x j
  bound : ∀ x, Winner.dot (map x) (map x) ≤ b * ∑ j ∈ I,(x j / columnNorm D j)^2

def Controlled.lift {b : ℝ} (L : Controlled D I b) : Lift D I where
  map := L.map
  zero := L.map.map_zero
  smooth := L.map.contDiff
  right := L.right

end HD44.Six.Counts.SparseRank.Tilt.Jet
