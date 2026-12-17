import HD44.WZFitted
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


def cov (n : ℕ) (F : Mat p) (d : Arr p) : CovArray p :=
  fun i j => gram (rowsOf F) i j + (d (i,j) + d (j,i))/(2 * Dsize n p)

def chart (n : ℕ) (F : Mat p) (q a : ℝ) (j : Fin p) (d : Arr p) :=
  √(cov n F d j j) * levelAt n (cov n F d) q a

theorem cov_zero (n : ℕ) (F : Mat p) : cov n F 0 = gram (rowsOf F) := by
  funext i j
  simp [cov]

theorem chart_zero (n : ℕ) [NeZero n] (F : Mat p) (q a : ℝ) (j : Fin p) :
    chart n F q a j 0 = columnNorm (rowsOf F) j * cut n (rowsOf F) q a := by
  rw [chart,cov_zero,norm_gram,level_gram]

theorem chart_center (n : ℕ) [NeZero n] (std : standardRows P) (fac : Factor P F) (q a : ℝ) (j : Fin p) :
    chart n F q a j 0 = cut n (rowsOf F) q a := by
  rw [chart_zero,unit_population std fac,one_mul]

end HD44.Six.Counts.SparseRank.Pop
