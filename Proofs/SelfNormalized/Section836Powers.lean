import SelfNormalized.Section836Price
import SelfNormalized.Section836Removal
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}
theorem k_linear (k : ℕ) : 1+(k:ℝ) ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.cast_succ];linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem to_power (ko : 1 ≤ k) (x : ℝ) (xn : 0 ≤ x) : x ≤ (1+x)^k :=
  le_trans (b:=(1+x)^1) (by simp) (pow_le_pow_right₀ (by linarith) ko)
theorem merge_power {x y : ℝ} (ko : 1 ≤ k) (xn : 0 ≤ x) (yn : 0 ≤ y) :
    x^k+y^k ≤ (2*(x+y))^k := by
  have l := pow_le_pow_left₀ xn (le_add_of_nonneg_right yn) k
  have h := pow_le_pow_left₀ yn (le_add_of_nonneg_left xn) k
  have q : (2:ℝ) ≤ 2^k :=
    by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ko
  rw [mul_pow]
  linarith only [l,h,mul_le_mul_of_nonneg_right q (pow_nonneg (add_nonneg xn yn) k)]

def deletionBase (a Y : ℝ) := (2*(1+Y))*2*(1+(√(stripBase a)+1))

theorem relative_remove (ko : 1 ≤ k) (dn : 0 ≤ D) (mo : 1 ≤ M)
    (big : 24*M ≤ a*L^2) (ml : 2*(1+C) ≤ M)
    (floor : exp (-C*k*D) ≤ Y) (size : exp (-D) ≤ r)
    (un : 0 ≤ U) (wn : 0 ≤ w) (density : w ≤ U^k) :
    removePrice k a (L*(1+k)*√D) (band M D k) (band M D k ^4) w ≤
      deletionBase a U ^ k * (r*Y) := by
  obtain ⟨dp,du,drop⟩ := band_scale (zero_le_one.trans mo) dn big k
  have u : 1+w ≤ (2*(1+U))^k := by
    have v := merge_power ko (by norm_num : (0:ℝ) ≤ 1) un
    rw [one_pow] at v
    exact (add_le_add le_rfl density).trans v
  have g := to_power ko (√(stripBase a)+1) (by positivity)
  refine (removal_bound dp du wn drop).trans ?_
  unfold deletionBase
  rw [mul_pow,mul_pow (2*(1+U))]
  exact mul_le_mul (mul_le_mul (mul_le_mul u (k_linear _) (by positivity) (by positivity))
    g (by positivity) (by positivity)) (band_factor ko dn ml floor size)
    (by positivity) (by positivity)
#print axioms relative_remove
end OrdinaryWildThreeHalves.Calibration.Endpoints
