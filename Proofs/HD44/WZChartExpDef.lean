import HD44.WZScatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {ι : Type} [Fintype ι]
open Uniform.Cubic (On extendI)
variable {Y : Rows n p} {q t η T : ℝ} {I : Finset (Fin p)} {θ : Vec p}
open scoped ContDiff

def chartExp (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (d : TrialPoly.Arr p) : ℂ :=
  -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
    ((TrialPoly.chart Y q t j d - boundAt (trim Y) q t j:ℝ):ℂ))

def shiftP (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (i : Fin n) : ℂ :=
  scatter1 Y (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1) i

def shiftQ (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (θ : Vec p)
    (v : I → ℝ) (i l : Fin n) : ℂ :=
  scatter2 Y (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1) i l

end HD44.Six.Counts.SparseRank.Tiles
