import HD44.XTailShell
import HD44.WScale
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


open scoped Matrix
variable {U : Set (I → ℝ)} {g : (I → ℝ) → ℝ}

def shellPrice (C T κ : ℝ) := Tiles.gaussCost * rimPrice C T κ

theorem shellPrice_pos (C T κ : ℝ) : 0 < shellPrice C T κ :=
  mul_pos Tiles.gaussCost_pos (mul_pos (exp_pos _) (thresholdPrice_pos ..))

theorem envelope_shell (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) (hn : 0 ≤ h) (hq : q*h ≤ 2) :
    (∫ x in Tiles.strip I y h, gaussEnvelope P I κ u x) ≤
      shellPrice C T κ ^ I.card * (q*h) * joint (table F q) I := by
  have b := (envelope_set kp law fac u (Tiles.strip_meas I y h)).2
  refine b.trans ?_
  rw [shellPrice,mul_pow,mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg Tiles.gaussCost_pos.le _)
  simp only [Tiles.strip,Set.mem_diff,Uniform.Cubic.orthant,Set.mem_setOf_eq,projection,Subtype.forall]
  rw [← mul_assoc]
  exact shell_minor kp law fac loc ne (fun i _ => select_abs I u i) hy hn hq

theorem envelope_shift_orthant (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) (hn : 0 ≤ h) (hq : q*h ≤ 2)
    (zy : ∀ i ∈ I, |z i - y i| ≤ h) (fi : IntegrableOn g U) (um : MeasurableSet U)
    (an : 0 ≤ A) (bd : ∀ x ∈ U, |g x| ≤ A^I.card * gaussEnvelope P I κ u x) :
    |(∫ x in Uniform.Cubic.orthant I z ∩ U,g x) -
      ∫ x in Uniform.Cubic.orthant I y ∩ U,g x| ≤
      (A * shellPrice C T κ)^I.card * (q*h) * joint (table F q) I := by
  have gi := envelope_integrable kp law fac u
  have step := Tiles.compare_shift fi gi um (fun _ => exp_nonneg _) hn zy (pow_nonneg an _) bd
  refine step.trans ((mul_le_mul_of_nonneg_left (envelope_shell kp law fac loc ne u hy hn hq)
    (pow_nonneg an _)).trans_eq ?_)
  rw [mul_pow]
  ring

def shiftPrice (A B C T κ : ℝ) :=
  (A * shellPrice C T κ) * (max 1 B * (exp 1)^100)

theorem shiftPrice_nn (an : 0 ≤ A) (B C T κ : ℝ) : 0 ≤ shiftPrice A B C T κ := by
  have sp := shellPrice_pos C T κ
  unfold shiftPrice
  positivity

theorem shiftPrice_cover (an : 0 ≤ A) (C T κ : ℝ) (ne : I.Nonempty)
    (bh : q*h ≤ B * (I.card:ℝ)^100 * goalRate n p) (F : Mat p) :
    (A * shellPrice C T κ)^I.card * (q*h) * joint (table F q) I ≤
      shiftPrice A B C T κ ^ I.card * goalRate n p * joint (table F q) I := by
  have a : (I.card:ℝ)^100 ≤ ((exp 1)^100)^I.card := by
    rw [pow_right_comm,←Real.exp_nat_mul,mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [add_one_le_exp (I.card:ℝ)]) _
  have b : B ≤ (max 1 B)^I.card :=
    (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) ne.card_pos.ne')
  have jn : 0 ≤ joint (table F q) I := by rw [joint_eq]; exact measureReal_nonneg
  have sp := shellPrice_pos C T κ
  conv_rhs => rw [shiftPrice, mul_pow, mul_pow (max _ _), mul_assoc _ _ (goalRate n p)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (bh.trans (mul_le_mul_of_nonneg_right (mul_le_mul b a (by positivity) (by positivity))
      goal_pos.le)) (by positivity)) jn

theorem envelope_shift_rate (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q - C/q ≤ y i) (hn : 0 ≤ h) (hq : q*h ≤ 2)
    (zy : ∀ i ∈ I, |z i - y i| ≤ h) (fi : IntegrableOn g U) (um : MeasurableSet U)
    (an : 0 ≤ A) (bd : ∀ x ∈ U, |g x| ≤ A^I.card * gaussEnvelope P I κ u x)
    (bh : q*h ≤ B * (I.card:ℝ)^100 * goalRate n p) :
    |(∫ x in Uniform.Cubic.orthant I z ∩ U,g x) -
      ∫ x in Uniform.Cubic.orthant I y ∩ U,g x| ≤
      shiftPrice A B C T κ ^ I.card * goalRate n p * joint (table F q) I :=
  (envelope_shift_orthant kp law fac loc ne u hy hn hq zy fi um an bd).trans
    (shiftPrice_cover an C T κ ne bh F)

end HD44.Six.Counts.SparseRank.Pop
