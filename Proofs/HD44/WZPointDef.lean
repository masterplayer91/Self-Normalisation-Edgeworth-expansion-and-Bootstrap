import HD44.WYProbeDef
import HD44.WZInputsDef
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


def probeScalar4 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ y.1
  let a := amp Y I s θ y.2
  let P := shiftP Y q t I θ y.2
  let Q := shiftQ Y q t I θ y.2
  c4 (a i) (P i) (Q i i)

theorem wave4_scalar (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (x v : I → ℝ) :
    wave4 Y q t I κ i u x v =
      gaussianWave Y I κ u x v * probeScalar4 Y q t I κ i u (x,v) := rfl

def probeScalar33 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ y.1
  let a := amp Y I s θ y.2
  let P := shiftP Y q t I θ y.2
  let Q := shiftQ Y q t I θ y.2
  c33 (a i) (a l) (P i) (P l) (Q i l + Q l i)

theorem wave33_scalar (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (u : I → Bool) (x v : I → ℝ) :
    wave33 Y q t I κ i l u x v =
      gaussianWave Y I κ u x v * probeScalar33 Y q t I κ i l u (x,v) := rfl

def probeScalar22 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ y.1
  let a := amp Y I s θ y.2
  let P := shiftP Y q t I θ y.2
  let Q := shiftQ Y q t I θ y.2
  c22 (a i) (P i) (Q i i)

theorem wave22_scalar (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (x v : I → ℝ) :
    wave22 Y q t I κ i u x v =
      gaussianWave Y I κ u x v * probeScalar22 Y q t I κ i u (x,v) := rfl

end HD44.Six.Counts.SparseRank.Tiles
