import HD44.XFBudget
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
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

def cost (M K L : ℝ) := 4*(1+4*M) + tiltPrice M K L

def pairPot (P : RowLaw p) (m : ℝ) (j : Slot p) (X : Rows n p) :=
  exp (m/4*centered P X j) + exp (-(m/4)*centered P X j)

def pot (P : RowLaw p) (m : ℝ) (θ : Vec p) (X : Rows n p) :=
  exp (2*sumScore n θ X) + ∑ j, pairPot P m j X

theorem pairPot_bd (P : RowLaw p) (n : ℕ) [NeZero n] (m : ℝ) (j : Slot p) :
    BD (fun X : Rows n p => pairPot P m j X) :=
  (((BD.const _).mul (centered_bd P n j)).ex).add
    (((BD.const _).mul (centered_bd P n j)).ex)

theorem pot_bd (P : RowLaw p) (n : ℕ) [NeZero n] (m : ℝ) (θ : Vec p) :
    BD (fun X : Rows n p => pot P m θ X) :=
  (((BD.const 2).mul (sumScore_bdd n θ)).ex).add (BD.sum univ (pairPot_bd P n m))

theorem iid_pot (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (lg : 2 ≤ logInv n p) (ko : k ≤ order n p)
    (h : |t| ≤ (k:ℝ)*Dsize n p/4) (j : Slot p) :
    (∫ X : Rows n p,exp (t*centered P X j) ∂sample P n) ≤
      exp (4*(1+4*M)*((k:ℝ)*Dsize n p)) := by
  have b := slot_exp law mn lg ko h j
  have y := productZ (rep n P) (fun _ x => t*centeredSlot P n j x)
  simp only [Z,rep,Mill.total,←mul_sum,sum_slot, prod_const,card_univ,Fintype.card_fin] at y
  refine Eq.trans_le y ((pow_le_pow_left₀ (integral_nonneg (fun x => exp_nonneg _)) b n).trans_eq ?_)
  rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem dim_pot (hm : Dsize n p ≤ m) :
    (1 + (Fintype.card (Slot p):ℝ)*2) ≤ exp (10*m) := by
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have mp := (size_lb (n:=n) (p:=p)).trans hm
  have d : (p:ℝ)^4 ≤ exp (4*m) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (pdim.trans (exp_le_exp.mpr hm)) 4).trans_eq ?_
    rw [←exp_nat_mul];norm_num
  rw [card_slot]
  push_cast
  rw [show 10*m = 6*m + 4*m by ring,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 7 ≤ exp (6*m) by linarith only [add_one_le_exp (6*m),mp]) (exp_nonneg _))
  linarith only [one_le_pow₀ (n:=4) pp,pow_le_pow_right₀ pp (by decide : 2 ≤ 4),
    pow_le_pow_right₀ pp (by decide : 3 ≤ 4),d]

theorem pot_bound (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (lg : 2 ≤ logInv n p) (ko : I.card ≤ order n p) (ne : I.Nonempty)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    let m := (I.card:ℝ)*Dsize n p
    (∫ X : Rows n p, pot P m θ X ∂sample P n) ≤ exp ((10+cost M K L)*m) := by
  intro m
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dm : Dsize n p ≤ m := le_mul_of_one_le_left (zero_le_one.trans size_lb) kp
  have mp : 0 ≤ m := zero_le_one.trans (size_lb.trans dm)
  have b : (∫ X : Rows n p,exp (2*sumScore n θ X) ∂sample P n) ≤ exp (cost M K L*m) := by
    change Z _ _ ≤ _
    rw [doubleScore_Z]
    refine (pow_le_pow_left₀ (integral_nonneg (fun _ => exp_nonneg _))
      (tilt_one_row law ht ko tp ln rs).1 n).trans ?_
    rw [←exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) mp
  have e (j : Slot p) :
      (∫ X : Rows n p,pairPot P m j X ∂sample P n) ≤ 2*exp (cost M K L*m) := by
    unfold pairPot
    rw [integral_add (((BD.const _).mul (centered_bd P n j)).ex.int _)
      (((BD.const _).mul (centered_bd P n j)).ex.int _),two_mul]
    have z : exp (4*(1+4*M)*m) ≤ exp (cost M K L*m) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (tiltPrice_nn ..)) mp)
    have h : |m/4| ≤ m/4 := (abs_of_nonneg (by positivity)).le
    exact add_le_add ((iid_pot law mn lg ko h j).trans z)
      ((iid_pot law mn lg ko ((abs_neg _).trans_le h) j).trans z)
  have i (j : Slot p) (_ : j ∈ univ) := (pairPot_bd P n m j).int (sample P n)
  unfold pot
  rw [integral_add (((BD.const _).mul (sumScore_bdd n θ)).ex.int _)
    (integrable_finset_sum _ i),integral_finset_sum _ i]
  refine (add_le_add b (sum_le_sum fun j _ => e j)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,add_mul (10:ℝ),exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dim_pot dm) (exp_nonneg _))
  exact le_of_eq (by ring)
end Annulus
end HD44.Six.Counts.SparseRank.Pop
