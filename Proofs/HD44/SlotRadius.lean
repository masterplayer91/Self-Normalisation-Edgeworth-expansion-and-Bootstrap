import HD44.FaceArrays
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

def coeffM (M : ℝ) := 4+2*M
def radius (M : ℝ) (x : Rows n p) (j : Fin p) :=
  coeffM M * eps n p + bigSquares x j
theorem cm (mn : 0 ≤ M) : 1 ≤ coeffM M := by unfold coeffM;linarith
theorem big_nn (x : Rows n p) (j : Fin p) : 0 ≤ bigSquares x j := by
  unfold bigSquares; positivity

theorem fourth_add (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have v : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have k := pow_le_pow_left₀ (sq_nonneg _) v 2
  linarith only [k,sq_nonneg (a^2-b^2)]

structure Regular (P : RowLaw p) (M : ℝ) (x : Rows n p) : Prop where
  mn : 0 ≤ M
  reg : Mill.design P M x
  rs : goalRate n p < 1
  lg : 1 ≤ logInv n p
  width : widthGram n p M 4 ≤ 1
  energy : Energy x

variable (reg : Regular P M x)
include reg

theorem radius_nn (j : Fin p) : 0 ≤ radius M x j :=
  add_nonneg (mul_nonneg (zero_le_one.trans (cm reg.mn)) eps_pos.le) (big_nn x j)

theorem radius_small (j : Fin p) : radius M x j ≤ widthGram n p M 4 := by
  have lp : 0 < logInv n p := lt_of_lt_of_le zero_lt_one reg.lg
  have h := (tail_bounds reg.reg reg.rs j).1
  have e := (le_div_iff₀ lp).mpr (by rw [mul_comm];exact h :
    bigSquares x j * logInv n p ≤ 4+2*M)
  have e2 := mul_nonneg (show 0 ≤ 4+2*M+2 by linarith [reg.mn]) (eps_pos (n:=n) (p:=p)).le
  unfold radius coeffM widthGram
  rw [show (4:ℝ)^2*(2*(4+2*M))/logInv n p = 32*((4+2*M)/logInv n p) by ring]
  linarith only [e,e2,big_nn x j]

theorem radius_charge (j : Fin p) : radius M x j ^4 ≤
    8*coeffM M^4*(goalRate n p+columnCost x j) := by
  have c := cm reg.mn
  have cl : 0 ≤ coeffM M := zero_le_one.trans c
  have l : 1 ≤ Dsize n p * logInv n p ^ 2 :=
    one_le_mul_of_one_le_of_one_le size_lb (one_le_pow₀ reg.lg)
  have b := big_nn x j
  have bd : bigSquares x j ≤ 1 :=
    (le_add_of_nonneg_left (mul_nonneg cl eps_pos.le)).trans
      ((radius_small reg j).trans reg.width)
  have u : bigSquares x j ^ 4 ≤ coeffM M ^4 * columnCost x j := by
    calc
      _ = bigSquares x j * bigSquares x j ^ 3 := by ring
      _ ≤ (Dsize n p*logInv n p^2)*bigSquares x j^3 :=
        mul_le_mul_of_nonneg_right (bd.trans l) (by positivity)
      _ ≤ coeffM M ^ 2 * columnCost x j := (tail_bounds reg.reg reg.rs j).2
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c (by decide : 2 ≤ 4)) (cc_nn x j)
  apply (fourth_add _ _).trans
  rw [mul_pow,rate_eq]
  linarith only [u]

theorem third_small (j k l : Fin p) :
    v3 x j k l ^2 ≤ 2*Dsize n p*∑ i,(z x k i*z x l i)^2 :=
  (sum_mul_sq_le_sq_mul_sq univ (z x j) (fun i => z x k i*z x l i)).trans
    (mul_le_mul_of_nonneg_right (reg.energy j) (sum_nonneg fun i _ => sq_nonneg _))

end Correction
end HD44.Six
