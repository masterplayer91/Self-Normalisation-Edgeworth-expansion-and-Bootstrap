import HD44.WZChartExpDef
import HD44.WZShiftDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

def diagWave (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n)
    (h : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  let θ := canonicalTilt Y I (selectSigns I u) κ x
  gaussianWave Y I κ u x v * Complex.exp ((h:ℂ)*amp Y I (selectSigns I u) θ v i ^ 2/2 +
    chartExp Y q t I θ v (h • shiftArr Y i))

namespace Diag

def offset (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (i : Fin n)
    (h : ℝ) (u : I → Bool) (y : ℝ) (j : I) :=
  selectSigns I u j * (√h*y*trim Y i j) / √(n:ℝ) -
    (TrialPoly.chart Y q t j (h • shiftArr Y i) - boundAt (trim Y) q t j)

def integrand (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n)
    (h : ℝ) (u : I → Bool) (x v : I → ℝ) (y : ℝ) :=
  let θ := canonicalTilt Y I (selectSigns I u) κ x
  let m := offset Y q t I i h u y
  gaussianWave Y I κ u x v * Complex.exp
    (Uniform.Cubic.pair (∑ j : I, θ j * m j) (∑ j : I, v j * m j))

end Diag
end HD44.Six.Counts.SparseRank.Tiles
