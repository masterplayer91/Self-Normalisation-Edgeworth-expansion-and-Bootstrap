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


theorem inverse_int (kp : 0 < κ) (law : Laws P M κ K b ρ) (rn : 0 ≤ R)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (u : I → Bool) (x : I → ℝ) :
    Integrable (obsInverse P n q a f R I κ J u x) := by
  have ht := (canonicalTilt_spec kp law I (fun j _ => select_abs I u j) x).1
  have red := rd.2.2.2.2
  exact (Osc.Retain.density_identity P red.2.1 red.1
    (region_point rd.1 rd.2.1 rd.2.2.1 rn (selectSigns I u))
    ht (extendI I x) (red.2.2 I ne io).1).1

theorem evenDensity_eq (kp : 0 < κ) (law : Laws P M κ K b ρ) (rn : 0 ≤ R)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (u : I → Bool) (x : I → ℝ) :
    Integrable (evenInverse P n q a f R I κ J u x) ∧
    evenDensity P n q a f R I κ J c u x =
      ((∫ v in (Uniform.Cubic.outside n I c)ᶜ, evenInverse P n q a f R I κ J u x v) /
        ((2*Real.pi:ℝ):ℂ)^I.card).re := by
  have i := inverse_int kp law rn rd ne io u x
  have j := inverse_int kp law rn rd ne io (swap u) x
  refine ⟨(i.add j).div_const _,?_⟩
  have e (a b d : ℂ) : (a/d).re / 2 + (b/d).re / 2 = ((a+b)/2/d).re := by
    conv_rhs => rw [div_right_comm,add_div,Complex.div_re,Complex.add_re]
    norm_num
    ring
  unfold evenDensity evenInverse
  rw [integral_div,integral_add i.integrableOn j.integrableOn, ←e,add_div]
  rfl

end HD44.Six.Counts.SparseRank.Pop
