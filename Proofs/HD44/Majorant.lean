import HD44.Incidence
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
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

theorem bound_small (reg : Regular P M x) (U : Majorant ω j H) :
    bound4 P x U ≤ 1024*H * widthGram n p M 4 ^2 := by
  have b (v : Quad p) : mono4 P x v ≤ 1024 * widthGram n p M 4 ^2 := by
    apply (mono_le P x v).trans
    have h := sum_le_sum (s:=univ) fun u _ => slot_small reg (v u)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    linarith only [h]
  have v := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (b (U.dir i)) (U.nn i)
  rw [←sum_mul] at v
  unfold bound4
  linarith only [v,mul_le_mul_of_nonneg_right U.mass (sq_nonneg (widthGram n p M 4))]

theorem bound_charge (reg : Regular P M x) (U : Majorant ω j H) :
    bound4 P x U ≤ 4*H*slotC M * (budget n 0 ω x + columnCost x j) := by
  have h (v : Quad p) :
      mono4 P x v ≤ slotC M * (4*goalRate n p + ∑ u,(v u).cost x) := by
    apply (mono_le P x v).trans
    have a := sum_le_sum (s:=univ) fun u _ => slot_charge reg (v u)
    simpa only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] using a
  have z := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (U.dir i)) (U.nn i)
  have pr (i : Fin U.count) (v : ℝ) (w : ℝ) :
      U.w i * (slotC M * (v+w)) = slotC M * (U.w i*v+U.w i*w) := by ring
  simp_rw [pr,←mul_sum,sum_add_distrib,←sum_mul] at z
  have gp := (goal_pos (n:=n) (p:=p)).le
  have sl : 0 ≤ slotC M := by unfold slotC; positivity
  have w := sum_nonneg (s:=univ) fun k _ => mul_nonneg (ω.nn k) (cc_nn x k)
  have v := mul_le_mul_of_nonneg_right U.mass gp
  have a := incidence_sum U x
  unfold bound4
  rw [price_id]
  linarith only [z, mul_le_mul_of_nonneg_left a sl, mul_le_mul_of_nonneg_left v sl,
    mul_nonneg (mul_nonneg U.pos sl) (add_nonneg w (cc_nn x j))]

theorem nn_bound (P : RowLaw p) (U : Majorant ω j H) (x : Rows n p) :
    0 ≤ bound4 P x U := sum_nonneg fun i _ => mul_nonneg (U.nn i) (abs_nonneg _)

end Correction
end HD44.Six
