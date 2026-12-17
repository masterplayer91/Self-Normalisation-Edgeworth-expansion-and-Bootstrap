import HD44.WZDiagDef
import HD44.WZShiftBound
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
open Uniform.Cubic (selectSigns len)
variable {κ : ℝ}

def rad (I : Finset (Fin p)) (y : (I → ℝ) × (I → ℝ)) := 1 + len I y.1 + len I y.2

theorem rad_one (I : Finset (Fin p)) : ∀ y, 1 ≤ rad I y := by
  intro y
  unfold rad
  exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans (le_add_of_nonneg_right (sqrt_nonneg _))

def probeArg (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Fin n)
    (h k : ℝ) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ y.1
  (h:ℂ)*amp Y I s θ y.2 i + (k:ℂ)*amp Y I s θ y.2 l +
    chartExp Y q t I θ y.2 (h^2 • shiftArr Y i + k^2 • shiftArr Y l)

def diagArg (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n)
    (h : ℝ) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :=
  let θ := canonicalTilt Y I (selectSigns I u) κ y.1
  (h:ℂ)*amp Y I (selectSigns I u) θ y.2 i ^ 2/2 +
    chartExp Y q t I θ y.2 (h • shiftArr Y i)

end HD44.Six.Counts.SparseRank.Tiles
