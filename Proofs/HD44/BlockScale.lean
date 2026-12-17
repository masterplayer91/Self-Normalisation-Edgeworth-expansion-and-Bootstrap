import HD44.BlockLength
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

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

theorem band_cap (loc : Location n p q T)
    (hi : |t| ≤ lastFrequency (goalRate n p/q)) :
    |t| * Dsize n p ^ 4 ≤ bandPrice T * (n:ℝ)^2 := by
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
  have y : |t| * goalRate n p ≤ bandPrice T * Dsize n p ^2 := by
    have b : 0 ≤ 2*(3+2*T)*Dsize n p := by nlinarith
    unfold bandPrice
    linarith only [z,mul_le_mul_of_nonneg_left qu b]
  rw [goalRate,←mul_div_assoc,div_le_iff₀ (by positivity)] at y
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Dsize n p ^2)
  linarith only [y]

theorem ratio_bound (loc : Location n p q T)
    (lo : Dsize n p < |t|) (hi : |t| ≤ lastFrequency (goalRate n p / q)) :
    |t| * Dsize n p^4 ≤ bandPrice T * Dsize n p * (n*frac n t)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := size_lb (n:=n) (p:=p)
  have d := zero_lt_one.trans_le dp
  have tp := band_lb loc.Ap
  rcases le_total 1 (t^2/n) with a|a
  · rw [frac,min_eq_left a,mul_one]
    exact (band_cap loc hi).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) dp) (by positivity))
  rw [frac,min_eq_right a,mul_div_cancel₀ _ np.ne']
  have z := pow_le_pow_left₀ d.le lo.le 3
  have g := mul_le_mul_of_nonneg_left z (show 0 ≤ |t| * Dsize n p by positivity)
  have h := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ bandPrice T)
    (show 0 ≤ Dsize n p * |t| ^4 by positivity)
  rw [←sq_abs t]
  linarith only [g,h]

def spanSize (n p m : ℕ) := (m:ℝ) * mu n p ^ 2

theorem span_bounds (loc : Location n p q T) (lo : Dsize n p < |t|)
    (hi : |t| ≤ lastFrequency (goalRate n p / q))
    (z : (m:ℝ)*frac n t ≤ A*Dsize n p) :
    spanSize n p m ≤ A ∧ |t| * (spanSize n p m)^2 ≤ A^2 * bandPrice T * Dsize n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have u := frac_lb loc.small lo
  have fp : 0 < n * frac n t := (by positivity : 0 < Dsize n p ^2).trans_le u
  have cp := (mu_pos (n:=n) (p:=p)).le
  have a : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((by unfold frac;positivity : 0 ≤ (m:ℝ)*frac n t).trans z) d
  have w : spanSize n p m * (n*frac n t) ≤ A*Dsize n p^2 := by
    unfold spanSize
    calc
      _ = m*frac n t * (n*mu n p^2) := by ring
      _ ≤ _ := by rw [mu_sq]; linarith only [mul_le_mul_of_nonneg_right z d.le]
  refine ⟨le_of_mul_le_mul_right (w.trans (mul_le_mul_of_nonneg_left u a)) fp,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n*frac n t)^2)
  have y := pow_le_pow_left₀ (by unfold spanSize;positivity) w 2
  linarith only [mul_le_mul_of_nonneg_left y (abs_nonneg t),
    mul_le_mul_of_nonneg_left (ratio_bound loc lo hi) (sq_nonneg A)]

end Osc
end HD44.Six
