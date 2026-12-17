import HD44.XFAverage
import HD44.XRSlotMoment
import HD44.XRSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}

private lemma exp_log_mul (lg : 2 ≤ logInv n p) (ko : k ≤ order n p) :
    (1+exp (logInv n p))*eps n p^2*(k:ℝ) ≤ 4 := by
  have ep := eps_pos (n:=n) (p:=p)
  obtain ⟨_,kl,_,eu⟩ := small_order lg ko
  have kl' : (k:ℝ) ≤ 2*exp (logInv n p) := by
    linarith only [kl,add_one_le_exp (logInv n p)]
  rw [logInv,exp_neg,exp_log ep] at kl' ⊢
  refine (mul_le_mul_of_nonneg_left kl' (by positivity :
    0 ≤ (1+(eps n p)⁻¹)*eps n p^2)).trans ?_
  calc
    _ = 2*(1+eps n p) := by field_simp; ring
    _ ≤ 4 := by linarith only [eu]

/-- The Taylor correction stays proportional to k times the logarithmic
dimension even after multiplying the one-row bound by n. -/
theorem slot_bill (bp : 0 ≤ B) (lg : 2 ≤ logInv n p)
    (ko : k ≤ order n p) (ht : |t| ≤ (k:ℝ)*Dsize n p/4) :
    (n:ℝ)*((1+exp (logInv n p))*(t^2*((1+B)*(mu n p ^ 2)^2))) ≤
      4*(1+B)*((k:ℝ)*Dsize n p) := by
  have bp' := bp
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have w : t^2 ≤ ((k:ℝ)*Dsize n p)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (by positivity) (ht.trans (div_le_self (by positivity) (by linarith))) 2
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (by positivity :
      0 ≤ (1+B)*(mu n p ^ 2)^2)) (by positivity : 0 ≤ 1+exp (logInv n p)))
    (Nat.cast_nonneg n)).trans ?_
  have a := mul_le_mul_of_nonneg_right (exp_log_mul lg ko)
    (show 0 ≤ (1+B)*((k:ℝ)*Dsize n p) by positivity)
  refine le_trans ?_ (a.trans_eq (by ring))
  rw [eps,←mu_sq]
  ring_nf
  exact le_rfl


theorem bd_raw (n : ℕ) [NeZero n] (s : Slot p) : BD (rawSlot n s) :=
  ⟨rawSlot_meas n s, _, pow_nonneg (cap_pos n p).le _, rawSlot_cap n s⟩

theorem bd_slot (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) : BD (centeredSlot P n s) :=
  (bd_raw n s).sub (BD.const _)

theorem slot_exp (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (lg : 2 ≤ logInv n p) (ko : k ≤ order n p) (ht : |t| ≤ (k:ℝ)*Dsize n p/4)
    (j : Slot p) :
    (∫ x,exp (t*centeredSlot P n j x) ∂(P:Measure (Vec p))) ≤
      exp (4*(1+4*M)*((k:ℝ)*Dsize n p)/n) := by
  let Y := fun x => t * rawSlot n j x
  let μ := (P:Measure (Vec p))
  have bound (x : Vec p) : |t*rawSlot n j x| ≤ logInv n p := by
    rw [abs_mul]
    have e := (rawSlot_cap n j x).trans
      (pow_le_pow_of_le_one (cap_pos n p).le (cap_le n p) (degree_lo j))
    refine (mul_le_mul ht e (abs_nonneg _) ((abs_nonneg _).trans ht)).trans ?_
    have h : cap n p^2*Dsize n p = 1 := Osc.Cubic.mu_cut n p
    rw [show (k:ℝ)*Dsize n p/4 * cap n p^2 =
      k/4*(cap n p^2*Dsize n p) by ring,h,mul_one]
    linarith only [(small_order lg ko).2.1, lg]
  have m : BD Y := (BD.const t).mul (bd_raw n j)
  have i : Integrable (fun x => 1+Y x) μ := (integrable_const (1:ℝ)).add (m.int _)
  have r2 : Integrable (fun x => (1+exp (logInv n p))*Y x^2) μ :=
    (m.sq.int _).const_mul _
  have d := integral_mono (m.ex.int μ) (i.add r2) (fun x => untilted_exp (bound x))
  simp only [Pi.add_apply,integral_add i r2,integral_add (integrable_const _) (m.int μ),
    integral_const,measureReal_univ_eq_one,one_smul] at d
  unfold Y μ at d
  simp only [mul_pow, integral_const_mul] at d
  have x := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rawSlot_square n mn law.mom j) (sq_nonneg t))
    (by positivity : 0 ≤ 1+exp (logInv n p))
  have z := (le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)).mpr
    (slot_bill (B:=4*M) (by linarith) lg ko ht)
  simp only [centeredSlot,mul_sub,exp_sub,div_eq_mul_inv]
  rw [integral_mul_const,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),←exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_eq_mul_inv] at z
  linarith only [x,z,d]
end Annulus
end HD44.Six.Counts.SparseRank.Pop
