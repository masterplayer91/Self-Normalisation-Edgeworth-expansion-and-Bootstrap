import HD44.XTailBlur
import HD44.XTailTarget
import HD44.XDef
import HD44.XCBounds
import HD44.XGSigmaDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}


def pairedWave (P : RowLaw p) (n : ℕ) [NeZero n] (q a U : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ x
  let d := extendI I v
  let f := faceCoef P n q a θ d
  let N := MarkLF.cutoff U I n
  prefactor I θ (extendI I x) 0 v *
    ((finiteWave P n (signDir s θ) (signDir s d) f N +
      finiteWave P n (signDir (-s) θ) (signDir (-s) d) f N)/2)

def PairedControl (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p)
    (q a U κ G : ℝ) (I : Finset (Fin p)) (u : I → Bool) (x v : I → ℝ) :=
  ‖pairedWave P n q a U I κ u x v -
      (gaussianWave P I κ u x v + popWave n P F q a I κ u x v)‖ ≤
    ‖gaussianWave P I κ u x v‖ * exp (G * I.card) * goalRate n p

end HD44.Six.Counts.SparseRank.Pop
