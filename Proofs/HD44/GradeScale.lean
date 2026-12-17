import HD44.GradeReverse
import HD44.Scales
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open scoped Classical
namespace Weighted
variable {a b c d f z : ℂ} {r e : ℝ}


variable [NeZero n] [NeZero p]
def factor (B : ℝ) := 128*B^3
def cutoff (e B : ℝ) := ((1+unitCost e)*factor B^4)⁻¹

theorem nnCost (e : ℝ) : 0 ≤ unitCost e := by
  unfold unitCost price rowConstant
  positivity

theorem cutoff_pos (e : ℝ) (bp : 1 ≤ B) : 0 < cutoff e B := by
  have bn := zero_lt_one.trans_le bp
  have en := nnCost e
  unfold cutoff factor
  positivity

theorem normalized_six :
    (n:ℝ)*mu n p^6 ≤ goalRate n p := by
  have a := one_le_pow₀ (size_lb (n:=n) (p:=p)) (n:=3)
  have h : 0 ≤ (n:ℝ)*mu n p^6 := by positivity
  refine (le_mul_of_one_le_right h a).trans_eq ?_
  rw [←rate_eq,eps,←mu_sq]
  ring

theorem scales {u : Fin n → ℝ} (bp : 1 ≤ B)
    (six : (∑ i, u i^6) ≤ B^6 * ((n:ℝ)*mu n p^6)) :
    128*(∑ i,u i^3) ≤ factor B*eps n p ∧
    128*(∑ i,u i^6) ≤ (factor B*eps n p)^4 := by
  have bn := zero_lt_one.trans_le bp
  constructor
  · have z := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => u i^3)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ←pow_mul] at z
    have h : (∑ i,u i^3)^2 ≤ (B^3*eps n p)^2 :=
      z.trans ((mul_le_mul_of_nonneg_left six (Nat.cast_nonneg n)).trans_eq (by unfold eps;ring))
    have mp := eps_pos (n:=n) (p:=p)
    have g : (∑ i,u i^3) ≤ B^3*eps n p := le_of_sq_le_sq h (by positivity)
    unfold factor
    linarith only [g]
  · rw [mul_pow,rate_eq]
    refine (mul_le_mul_of_nonneg_left (six.trans
      (mul_le_mul_of_nonneg_left normalized_six (by positivity))) (by norm_num : (0:ℝ) ≤ 128)).trans ?_
    rw [←mul_assoc,factor,mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ bp (by decide : 6 ≤ 3*4)) (by positivity) (by norm_num)) goal_pos.le

theorem below {u : Fin n → ℝ} (bp : 1 ≤ B) (rate : goalRate n p < cutoff e B)
    (six : (∑ i, u i^6) ≤ B^6 * ((n:ℝ)*mu n p^6)) :
    factor B * eps n p ≤ 1 ∧ unitCost e * (∑ i,u i^6) ≤ 1 := by
  have ep := nnCost e
  have bn := zero_lt_one.trans_le bp
  have hp : 0 < (1+unitCost e)*factor B^4 := by unfold factor;positivity
  have small : (1+unitCost e)*(factor B*eps n p)^4 ≤ 1 := by
    rw [mul_pow,rate_eq,←mul_assoc,mul_comm]
    rw [cutoff,←one_div] at rate
    exact ((lt_div_iff₀ hp).mp rate).le
  have h := (scales bp six).2
  have a : 0 ≤ ∑ i,u i^6 := by positivity
  have g := mul_le_mul_of_nonneg_left (show (∑ i,u i^6) ≤ (factor B*eps n p)^4 by
    linarith only [h,a]) ep
  constructor
  · refine le_of_not_gt (fun hb => ?_)
    have q := one_lt_pow₀ hb (by decide : (4:ℕ) ≠ 0)
    linarith only [q,small,mul_nonneg ep (by positivity : 0 ≤ (factor B*eps n p)^4)]
  · linarith only [g,small,show 0 ≤ (factor B*eps n p)^4 by positivity]

end Weighted

end Cubic
end Uniform
end HD44.Six
