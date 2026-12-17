import HD44.SlotScatter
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

open HD44.Six
theorem point_four (rs : goalRate n p < 1) (a : ℝ) :
    Dsize n p * (mu n p*core (HD44.Six.cutoff n p) a)^4 ≤
    Dsize n p * mu n p ^4 * (core (Hcore n p) a)^4 +
      mu n p^2 * extraSq (Hcore n p) (HD44.Six.cutoff n p) a := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  by_cases high : HD44.Six.cutoff n p < |a|
  · simp [core,high,(core_le_cut rs).trans_lt high,extraSq,not_le.mpr high]
  by_cases low : Hcore n p < |a|
  · have h := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp high) 2
    rw [sq_abs,HD44.Six.cutoff,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      le_div_iff₀ (by positivity : 0 < Dsize n p^2)] at h
    have e : Dsize n p * (mu n p)^2 * a^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ d
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (mu n p)),
        mu_sq (n:=n) (p:=p)]
    simp only [core,high,if_false,low,if_true,extraSq,not_lt.mp high,and_self]
    linarith only [mul_le_mul_of_nonneg_right e
      (mul_nonneg (sq_nonneg (mu n p)) (sq_nonneg a))]
  · simp [core,low,high,extraSq,mul_pow,mul_assoc]

theorem abs4 (a b c d : ℝ) : |a*(b*c*d)| ≤ a^4+b^4+c^4+d^4 := by
  have u (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [show a*(b*c*d) = (a*b)*(c*d) by ring]
  linarith only [u (a*b) (c*d),sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),
    sq_nonneg (a^2),sq_nonneg (b^2),sq_nonneg (c^2),sq_nonneg (d^2)]

include reg
theorem diagonal_bound (j : Fin p) :
    Dsize n p*(∑ i,z x j i^4) ≤ radius M x j := by
  have u := sum_le_sum (s:=univ) fun i _ => point_four reg.rs (x i j)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,extra_id] at u
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have h := mul_le_mul_of_nonneg_left (reg.reg.2.1 j)
    (mul_nonneg d.le (sq_nonneg (mu n p)))
  have m : Dsize n p*mu n p ^ 2 * coreBound n p M = coeffM M * (eps n p)^2 := by
    unfold coreBound coeffM eps; rw [←mu_sq];ring
  rw [m] at h
  have et : eps n p ≤ 1 := by
    have r := reg.rs
    rw [←rate_eq] at r
    exact le_of_not_gt fun he => (not_le_of_gt r) (one_le_pow₀ he.le)
  have zt := mul_le_mul_of_nonneg_left
    (show eps n p ^ 2 ≤ eps n p by nlinarith [eps_pos (n:=n) (p:=p)])
    (zero_le_one.trans (cm reg.mn))
  unfold z trim radius
  linarith only [u,h,zt]

theorem v4_bound (j k l m : Fin p) :
    |v4 x j k l m| ≤ radius M x j + radius M x k + radius M x l + radius M x m := by
  have b := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun i _ => abs4 (z x j i) (z x k i) (z x l i) (z x m i))
  simp only [sum_add_distrib] at b
  apply (le_mul_of_one_le_left (abs_nonneg _) (size_lb (n:=n) (p:=p))).trans
  unfold v4
  linarith only [mul_le_mul_of_nonneg_left b (zero_le_one.trans (size_lb (n:=n) (p:=p))),
    diagonal_bound reg j,diagonal_bound reg k,diagonal_bound reg l,diagonal_bound reg m]

theorem v3_bound (j k l : Fin p) : v3 x j k l ^ 2 ≤
    radius M x k + radius M x l := by
  have y := sum_le_sum (s:=univ) fun i _ =>
    (show 2*(z x k i*z x l i)^2 ≤ z x k i^4 + z x l i^4 by
      nlinarith [sq_nonneg (z x k i ^2-z x l i ^2)])
  rw [←mul_sum,sum_add_distrib] at y
  linarith only [third_small reg j k l, mul_le_mul_of_nonneg_left y
      (zero_le_one.trans (size_lb (n:=n) (p:=p))),diagonal_bound reg k,diagonal_bound reg l]

end Correction
end HD44.Six
