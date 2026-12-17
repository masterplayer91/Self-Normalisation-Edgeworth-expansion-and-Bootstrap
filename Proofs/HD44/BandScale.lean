import HD44.LiftLoss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

def bandPrice (T : ℝ) := 2*T*(3+2*T)
theorem band_lb (tp : 1 ≤ T) : 2 ≤ bandPrice T := by unfold bandPrice; nlinarith

theorem band_log (loc : Location n p q T) :
    log (1+2/(goalRate n p / q)) ≤ (3+2*T)*Dsize n p := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have np' := zero_lt_one.trans_le np
  have dp := size_lb (n:=n) (p:=p)
  have d := zero_lt_one.trans_le dp
  have tp := loc.Ap
  have qp := loc.sp
  have qu : q ≤ T*Dsize n p := by nlinarith [loc.up,one_le_mul_of_one_le_of_one_le tp dp]
  have u : 2/(goalRate n p/q) ≤ 2*T*(n:ℝ)^2 := by
    unfold goalRate;field_simp
    rw [div_le_iff₀ (by positivity : 0 < Dsize n p ^ 6)]
    have uq := qu.trans (mul_le_mul_of_nonneg_left
      (show Dsize n p ≤ Dsize n p ^6 from le_self_pow₀ dp (by decide)) (zero_le_one.trans tp))
    linarith only [mul_le_mul_of_nonneg_left uq (sq_nonneg (n:ℝ))]
  have le : 1+2/(goalRate n p/q) ≤ (1+2*T)*(n:ℝ)^2 := by nlinarith
  have e := Real.log_le_log (by have := goal_pos (n:=n) (p:=p); positivity :
    0 < 1+2/(goalRate n p/q)) le
  rw [Real.log_mul (by linarith : 1+2*T ≠ 0) (by positivity),log_pow] at e
  have l : log (n:ℝ) ≤ Dsize n p := by unfold Dsize;linarith [log_natCast_nonneg p]
  have z := log_le_sub_one_of_pos (show 0 < 1+2*T by linarith)
  push_cast at e
  nlinarith [mul_le_mul_of_nonneg_left dp (zero_le_one.trans tp)]

theorem band_height (loc : Location n p q T)
    (hi : |t| ≤ lastFrequency (goalRate n p / q)) :
    |t| * widthScale n p ≤ bandPrice T * √(goalRate n p) := by
  have tp := loc.Ap
  have qp := loc.sp
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := size_lb (n:=n) (p:=p)
  have d := zero_lt_one.trans_le dp
  have rp := goal_pos (n:=n) (p:=p)
  have qu : q ≤ T*Dsize n p := by nlinarith [loc.up,one_le_mul_of_one_le_of_one_le tp dp]
  have h : √(4*log (1+2/(goalRate n p / q))) ≤ 2*(3+2*T)*Dsize n p := by
    rw [Real.sqrt_le_iff]
    have g : 1 ≤ (3+2*T)*Dsize n p := one_le_mul_of_one_le_of_one_le (by linarith) dp
    exact ⟨by nlinarith,by nlinarith only [band_log loc,g,show (3+2*T)*Dsize n p ≤ ((3+2*T)*Dsize n p)^2 by nlinarith]⟩
  have z := ((le_div_iff₀ (div_pos rp qp)).mp hi).trans h
  rw [←mul_div_assoc,div_le_iff₀ qp] at z
  have y : |t| * goalRate n p ≤ bandPrice T * Dsize n p ^3 := by
    have a : Dsize n p ^2 ≤ Dsize n p ^3 := pow_le_pow_right₀ dp (by decide)
    have b : 0 ≤ 2*(3+2*T)*Dsize n p := by nlinarith
    unfold bandPrice
    linarith only [z,mul_le_mul_of_nonneg_left qu b,
      mul_le_mul_of_nonneg_left a (show 0 ≤ 2*T*(3+2*T) by nlinarith)]
  have c : √(goalRate n p) = Dsize n p^3/n := by
    have eq : goalRate n p = (Dsize n p^3/n)^2 := by unfold goalRate;rw [div_pow,←pow_mul]
    rw [eq,Real.sqrt_sq (by positivity)]
  rw [c,←mul_div_assoc,le_div_iff₀ np]
  convert y using 1
  unfold goalRate widthScale;field_simp <;> ring

theorem damping_scale (loc : Location n p q T)
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q)) :
    |t| * widthScale n p ≤ bandPrice T * √(goalRate n p) * min 1 (t^2/n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have g := goal_pos (n:=n) (p:=p)
  rcases le_total 1 (t^2/n) with u|u
  · rw [min_eq_left u,mul_one]; exact band_height loc hi
  rw [min_eq_right u]
  have b : goalRate n p ≤ bandPrice T * √(goalRate n p) := by
    have h := Real.sqrt_le_sqrt loc.small
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt g.le,Real.sqrt_nonneg (goalRate n p),band_lb loc.Ap]
  rw [←mul_div_assoc,le_div_iff₀ np]
  have z : |t| ≤ t^2 := by nlinarith [sq_abs t]
  have e : |t| * widthScale n p * n = goalRate n p * |t| := by unfold goalRate widthScale;field_simp <;> ring
  rw [e]
  exact mul_le_mul b z (abs_nonneg _) (g.le.trans b)
end Osc
end HD44.Six
