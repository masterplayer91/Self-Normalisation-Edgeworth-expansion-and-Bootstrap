import HD44.UChangeTilt
import HD44.UWave
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (popLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C M K A t : ℝ}
variable {P Q : RowLaw p} {s d z a θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}
variable {Y : Correction.Faces n p} {F : Fin p → Cubic p}

/-- Exponential change of measure on a measurable chart, without
an additional integrability or dimension bound. -/
theorem popWave_transfer
    (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (md : MeasurableSet D) (hf : ∀ j, Y j = (F j).face)
    (ht : ∀ j, θ j = s j * d j) (z : Vec p) (t : ℝ) :
    ‖∫ X in D, popWave Y (fun j => (F j).const) s d z t X ∂sample P n‖ =
      Z (P:Measure (Vec p)) (score n θ) ^ n *
        ‖∫ X in D, blockWave n F (fun j => (F j).shift) s d z t X ∂sample Q n‖ := by
  let B : Rows n p → ℂ := blockWave n F (fun j => (F j).shift) s d z t
  have e : (∫ X in D, popWave Y (fun j => (F j).const) s d z t X ∂sample P n) =
      popPhase n F z t * (Z (P:Measure (Vec p)) (score n θ) ^ n •
        (∫ X in D, B X ∂sample Q n)) := by
    rw [←integral_indicator md,←integral_indicator md,
      change_score eq (D.indicator B),←integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun X => ?_
    by_cases h : X ∈ D
    · simpa only [Set.indicator_of_mem h] using popWave_decomposition hf ht z t X
    · simp [h]
  have hn : 0 ≤ Z (P:Measure (Vec p)) (score n θ) :=
    integral_nonneg fun _ => (exp_pos _).le
  rw [e,norm_mul,popPhase_norm,one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hn n)]

end HD44.Six.Osc.Retain
