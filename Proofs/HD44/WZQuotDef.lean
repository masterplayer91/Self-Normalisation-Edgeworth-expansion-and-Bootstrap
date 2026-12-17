import HD44.WZDiagDef
import HD44.WZScalarDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


def quot4 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n) (h : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  stencil4 (fun s => probeWave Y q t I κ i i s 0 u x v) h

def quot33 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i l : Fin n) (h : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  stencil33 (fun s w => probeWave Y q t I κ i l s w u x v) h

def quot22 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n) (h : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  stencil22 (fun s => diagWave Y q t I κ i s u x v) h
end HD44.Six.Counts.SparseRank.Tiles
