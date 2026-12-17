import HD44.XTailFlip
import HD44.WYTail
import HD44.WPre
import HD44.WCoreMass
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

set_option maxHeartbeats 500000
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


theorem evenDensity_int (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (rd : ObservedReady P n q a A R T κ J c L G f)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (u : I → Bool) :
    IntegrableOn (evenDensity P n q a f R I κ J c u) (innerBall n I H) :=
  ((lowDensity_integrable kp law room rd ne io u).add
    (lowDensity_integrable kp law room rd ne io (swap u))).div_const _

theorem lowMass_even (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (rd : ObservedReady P n q a A R T κ J c L G f)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (t : Vec p) :
    lowMass P n q a f R I κ J c H t =
      ∑ u, ∫ x in Uniform.Cubic.orthant I t ∩ innerBall n I H,
        evenDensity P n q a f R I κ J c u x := by
  let E := Uniform.Cubic.orthant I t ∩ innerBall n I H
  let d := lowDensity P n q a f R I κ J c
  have ig (u : I → Bool) : IntegrableOn (d u) E :=
    (lowDensity_integrable kp law room rd ne io u).mono_set Set.inter_subset_right
  have eq (u : I → Bool) : (∫ x in E, evenDensity P n q a f R I κ J c u x) =
      ((∫ x in E, d u x) + ∫ x in E, d (swap u) x)/2 := by
    unfold evenDensity d
    rw [integral_div,integral_add (ig u) (ig (swap u))]
  have r : (∑ u, ∫ x in E, d (swap u) x) = ∑ u, ∫ x in E, d u x :=
    Equiv.sum_comp (⟨swap,swap,swap_twice,swap_twice⟩ : (I → Bool) ≃ (I → Bool))
      (fun u => ∫ x in E, d u x)
  change (∑ u, ∫ x in E, d u x) = ∑ u, ∫ x in E, evenDensity P n q a f R I κ J c u x
  simp_rw [eq]
  rw [←sum_div,sum_add_distrib,r]
  ring

end HD44.Six.Counts.SparseRank.Pop
