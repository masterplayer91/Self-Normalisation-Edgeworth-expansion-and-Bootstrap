import HD44.RBlockFit
import HD44.RBlockRescale
import HD44.RBlockCostsObservedDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff

open Osc.Cubic.Observed

theorem observed_words {G : Rows p p} (mn : 0 ≤ M) (kp : 0 < κ)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (reg : Regime n p M κ)
    (cl : withinChart P n M (gram G)) (h : Tilt.Central n G q η T t)
    (I : Finset (Fin p)) (ne : I.Nonempty) (hi : I.card ≤ order n p) :
    MinorWords n G q t I (wordPrice η T (4/κ)) := by
  obtain ⟨L⟩ := Tilt.Jet.controlled_chart mn kp law reg cl hi
  have bn : 0 ≤ 4/κ := by positivity
  have low := Tilt.Jet.diagonal_below h loc bn ne L
  unfold diagonal at low
  rw [←rescaled_hits n G] at low
  intro vs len
  have bnd := block_raw (trialOffset_eq n G) (rescaled_safe n h.gate.safeX)
    (rescaled_lower (chart_lower law.std reg cl)) (level_pos loc.Ap) (location_lower loc)
    h.interior.le bn ne (rescaled_controlled n L) low vs len
  rw [rescaled_hits] at bnd
  exact bnd

end Counts.SparseRank.TrialPoly
end HD44.Six
