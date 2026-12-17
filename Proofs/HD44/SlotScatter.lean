import HD44.SlotRadius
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

def extraSq (H U y : ℝ) := if H < |y| ∧ |y| ≤ U then y^2 else 0

theorem extra_id (x : Rows n p) (j : Fin p) :
    mu n p ^2 * ∑ i,extraSq (Hcore n p) (HD44.Six.cutoff n p) (x i j) =
      bigSquares x j := by
  simp [bigSquares,tails,extraSq,Finset.sum_filter,mul_sum,mul_ite]

theorem one_extra {H U : ℝ} (hu : H ≤ U) (a b : ℝ) :
    |core U a * core U b - core H a * core H b| ≤
      extraSq H U a + extraSq H U b := by
  have pos (v : ℝ) : 0 ≤ extraSq H U v := by unfold extraSq; split <;> positivity
  by_cases atail : U < |a|
  · rw [show core U a = 0 from if_pos atail,show core H a = 0 from if_pos (hu.trans_lt atail)]
    simpa using add_nonneg (pos a) (pos b)
  by_cases btail : U < |b|
  · rw [show core U b = 0 from if_pos btail,show core H b = 0 from if_pos (hu.trans_lt btail)]
    simpa using add_nonneg (pos a) (pos b)
  unfold core extraSq
  simp only [atail,btail,not_lt.mp atail,not_lt.mp btail, and_true,if_false]
  have h : |a| * |b| ≤ a^2+b^2 := by
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]
  by_cases u : H < |a| <;> by_cases v : H < |b| <;>
    simp [u,v,abs_mul]
  · exact h
  · exact (mul_le_mul_of_nonneg_left ((not_lt.mp v).trans u.le) (abs_nonneg _)).trans
      (by rw [←sq,sq_abs])
  · exact (mul_le_mul_of_nonneg_right ((not_lt.mp u).trans v.le) (abs_nonneg _)).trans
      (by rw [←sq,sq_abs])

def v2 (P : RowLaw p) (x : Rows n p) (j k : Fin p) :=
  mu n p^2 * (gram (trim x) j k - n*correl P j k)

include reg
theorem v2_bound (j k : Fin p) :
    |v2 P x j k| ≤ radius M x j + radius M x k := by
  have s := sum_le_sum (s:=univ) fun i _ =>
    one_extra (core_le_cut reg.rs) (x i j) (x i k)
  have y := (abs_sum_le_sum_abs _ _).trans s
  rw [sum_sub_distrib,sum_add_distrib] at y
  have v := mul_le_mul_of_nonneg_left y (sq_nonneg (mu n p))
  rw [mul_add,extra_id,extra_id] at v
  have h := mul_le_mul_of_nonneg_left (reg.reg.2.2 j k) (mu_pos (n:=n) (p:=p)).le
  have id : mu n p * coreBound n p M = coeffM M * eps n p := by
    unfold coreBound coeffM eps; rw [←mu_sq];ring
  rw [id] at h
  have nn := mul_nonneg (zero_le_one.trans (cm reg.mn)) (eps_pos (n:=n) (p:=p)).le
  unfold v2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have b := mul_le_mul_of_nonneg_left
    (abs_sub_le (gram (trim x) j k)
      (∑ i, core (Hcore n p) (x i j)*core (Hcore n p) (x i k)) (n*correl P j k))
    (sq_nonneg (mu n p))
  unfold radius gram trim
  unfold gram trim at b
  linarith only [v,b,h,nn]

end Correction
end HD44.Six
