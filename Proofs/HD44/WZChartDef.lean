import HD44.TrialPolyChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}

/-- Covariance displacement induced by a single appended row. The
factor 34 compensates for the two symmetric scatter entries. -/
def shiftArr (Y : Rows n p) (i : Fin n) : Arr p :=
  fun r => mu n p ^ 2 * (trim Y i r.1 * trim Y i r.2) / 34

theorem shiftArr_scatter (Y : Rows n p) (i l : Fin n) (s w : ℝ) :
    scatterAt Y (s^2 • shiftArr Y i + w^2 • shiftArr Y l) =
      gram (extendRows (trim Y) (trim Y i) (trim Y l) s w) := by
  funext j k
  simp only [scatterAt,shiftArr,extended_gram,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have mp := mu_pos (n:=n) (p:=p)
  field_simp
  ring

end HD44.Six.Counts.SparseRank.Tiles
