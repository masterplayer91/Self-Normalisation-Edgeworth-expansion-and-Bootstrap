import SelfNormalized.Section835Transfer
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000

/-- The last signed layer is one below the truncation order. -/
def lastIndex (r : ℝ) := ⌈4*log (exp 1/r)⌉₊ - 1

theorem last_layer (rp : 0 < r) (ru : r ≤ 1) :
    1 ≤ lastIndex r ∧ lastIndex r + 1 = ⌈4*log (exp 1/r)⌉₊ ∧
      (1/2:ℝ)^(lastIndex r) ≤ r^2 := by
  have h := Nat.le_ceil (4*log (exp 1/r))
  have a : 4*log (exp 1/r) = 4*(1-log r) := by
    rw [log_div (exp_pos _).ne' rp.ne',log_exp]
  have w := log_nonpos rp.le ru
  have m : 4 ≤ ⌈4*log (exp 1/r)⌉₊ := by
    have u : (4:ℝ) ≤ ↑⌈4*log (exp 1/r)⌉₊ := by linarith only [a,h,w]
    exact_mod_cast u
  have v : lastIndex r+1 = ⌈4*log (exp 1/r)⌉₊ := by unfold lastIndex;omega
  refine ⟨by unfold lastIndex;omega,v,?_⟩
  have b : (1:ℝ)/2 ≤ log 2 := by
    have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at u
    linarith
  rw [← v,Nat.cast_add,Nat.cast_one] at h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_div (by norm_num) (by norm_num),log_one,log_pow]
  push_cast
  linarith only [a,h,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (lastIndex r))]

theorem order_rate [NeZero n] [NeZero p] (small : logSize n p^3/n ≤ 1) :
    1 ≤ lastIndex (rate n p) ∧
    (1/2:ℝ)^lastIndex (rate n p) ≤ logSize n p^3/n := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have rp : 0 < rate n p := by unfold rate;positivity
  have u := last_layer rp (le_of_sq_le_sq (by rw [rate_squared,one_pow];exact small) zero_le_one)
  exact ⟨u.1,u.2.2.trans_eq rate_squared⟩
#print axioms order_rate
end OrdinaryWildThreeHalves.Calibration.Endpoints
