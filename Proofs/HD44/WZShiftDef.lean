import HD44.WZChartDef
import HD44.WYTailDef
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
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}

/-- Shift in selected spatial coordinates, including the change in the
sparse Gaussian cutoff and the change in the column norm. -/
def probeShift (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (i l : Fin n)
    (h k : ℝ) (u : I → Bool) (j : I) :=
  selectSigns I u j * (h * trim Y i j + k * trim Y l j) / √(n:ℝ) -
    (TrialPoly.chart Y q t j (h^2 • shiftArr Y i + k^2 • shiftArr Y l) -
      boundAt (trim Y) q t j)

def probeWave (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (h k : ℝ) (u : I → Bool) (x v : I → ℝ) :=
  let θ := canonicalTilt Y I (selectSigns I u) κ x
  let m := probeShift Y q t I i l h k u
  gaussianWave Y I κ u x v * Complex.exp
    (Uniform.Cubic.pair (∑ j : I, θ j * m j) (∑ j : I, v j * m j))

end HD44.Six.Counts.SparseRank.Tiles
