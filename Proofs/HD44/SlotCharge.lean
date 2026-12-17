import HD44.SlotMixed
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable (reg : Regular P M x)

/-- Expand around the population correlation and zero cubic and quartic slots.
Centering constants can be shifted into the resulting cubic polynomial. -/
inductive Slot (p : ℕ) where
  | cov : Fin p → Fin p → Slot p
  | third : Fin p → Fin p → Fin p → Slot p
  | fourth : Fin p → Fin p → Fin p → Fin p → Slot p

def Slot.lab : Slot p → Fin 4 → Fin p
  | .cov j k => ![j,k,j,k]
  | .third j k l => ![j,k,l,l]
  | .fourth j k l m => ![j,k,l,m]

def Slot.increment (P : RowLaw p) (x : Rows n p) : Slot p → ℝ
  | .cov j k => v2 P x j k
  | .third j k l => v3 x j k l
  | .fourth j k l m => v4 x j k l m

def Slot.cost (x : Rows n p) (s : Slot p) := ∑ i,columnCost x (s.lab i)
def slotC (M : ℝ) := 128 * coeffM M ^ 4

include reg

theorem slot_small (s : Slot p) : Slot.increment P x s ^ 4 ≤
    256*widthGram n p M 4 ^ 2 := by
  let W := widthGram n p M 4
  have f (v : ℝ) (b : |v| ≤ 4*W) : v^4 ≤ 256*W^2 := by
    have a := pow_le_pow_left₀ (abs_nonneg v) b 4
    have d : 0 ≤ W := by linarith [abs_nonneg v]
    have h : W^2 ≤ 1 := by nlinarith [show W ≤ 1 from reg.width]
    rw [Even.pow_abs (by decide : Even 4)] at a
    linarith only [a,mul_le_mul_of_nonneg_left h (sq_nonneg W)]
  have u (j : Fin p) : radius M x j ≤ W := radius_small reg j
  cases s with
  | cov j k =>
    apply f
    exact (v2_bound reg j k).trans (by linarith [u j,u k,radius_nn reg j])
  | third j k l =>
    have t := pow_le_pow_left₀ (sq_nonneg _)
      ((v3_bound reg j k l).trans (show radius M x k + radius M x l ≤ 2*W by
        linarith [u k,u l])) 2
    change v3 x j k l ^4 ≤ 256*W^2
    linarith only [t,sq_nonneg W]
  | fourth j k l m =>
    apply f
    exact (v4_bound reg j k l m).trans (by linarith [u j,u k,u l,u m])

theorem slot_charge (s : Slot p) : Slot.increment P x s ^ 4 ≤
    slotC M * (goalRate n p + s.cost x) := by
  have cl : 128 ≤ slotC M := by
    unfold slotC
    linarith only [one_le_pow₀ (cm reg.mn) (n:=4)]
  have gp := (goal_pos (n:=n) (p:=p)).le
  have c (j : Fin p) := cc_nn x j
  have a : 0 ≤ coeffM M ^4 := by positivity
  cases s with
  | cov j k =>
    have h := pow_le_pow_left₀ (abs_nonneg _) (v2_bound reg j k) 4
    rw [Even.pow_abs (by decide : Even 4)] at h
    simp [Slot.increment,Slot.cost,Slot.lab,Fin.sum_univ_succ,slotC]
    linarith only [h, fourth_add (radius M x j) (radius M x k),
      radius_charge reg j,radius_charge reg k,mul_nonneg a (c j),mul_nonneg a (c k)]
  | third j k l =>
    simp [Slot.increment,Slot.cost,Slot.lab,Fin.sum_univ_succ]
    refine (third_pow reg.energy j k l).trans ?_
    exact le_trans (b:=128*(goalRate n p+
      (columnCost x j + (columnCost x k + (columnCost x l + columnCost x l)))))
      (by linarith [c j,c k,c l]) (mul_le_mul_of_nonneg_right cl
        (by linarith [c j,c k,c l]))
  | fourth j k l m =>
    have t : |v4 x j k l m| ≤ 4 := (v4_bound reg j k l m).trans (by
      linarith [radius_small reg j,radius_small reg k,radius_small reg l,
        radius_small reg m,reg.width])
    have u := pow_le_pow_left₀ (abs_nonneg _) t 2
    rw [sq_abs] at u
    have v := (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (size_lb (n:=n) (p:=p)) (n:=2))).trans (fourth_sq reg.energy j k l m)
    simp [Slot.increment,Slot.cost,Slot.lab,Fin.sum_univ_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cl (by linarith [c j,c k,c l,c m]))
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (v4 x j k l m)),v,
      c j,c k,c l,c m,gp]

end Correction
end HD44.Six
