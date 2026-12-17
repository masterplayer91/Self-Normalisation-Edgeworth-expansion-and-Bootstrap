import HD44.TailMarked
import HD44.Nonzero
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

def amp (n : ℕ) (s : ℝ) := s / √(n:ℝ)
structure Location (n p : ℕ) (s A : ℝ) : Prop where
  Ap : 1 ≤ A
  sp : 0 < s
  up : s^2 ≤ A*Dsize n p
  price : p*(exp (-(s^2)/2)/s) ≤ A
  small : goalRate n p ≤ 1

theorem pdim : (p:ℝ) ≤ exp (Dsize n p) :=
  (le_mul_of_one_le_left (Nat.cast_nonneg p)
    (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)).trans expD

variable (h : Location n p s A)
include h
theorem ap : 0 < amp n s := div_pos h.sp (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
theorem amp_sq : amp n s ^2 * n = s^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [amp,div_pow,Real.sq_sqrt np.le,div_mul_cancel₀ _ np.ne']

theorem amp_cap : amp n s * cutoff n p ≤ A := by
  have d := size_lb (n:=n) (p:=p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold amp cutoff
  rw [div_mul_div_cancel₀ (Real.sqrt_pos.mpr np).ne']
  apply (div_le_iff₀ (by linarith : 0 < Dsize n p)).mpr
  have e := one_le_mul_of_one_le_of_one_le h.Ap d
  nlinarith [h.up]

theorem amp_sq_cap : amp n s^2 * cutoff n p^2 ≤ A / Dsize n p := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [cutoff,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),←mul_div_assoc,amp_sq h]
  rw [div_le_div_iff₀ (by positivity) d]
  linarith only [mul_le_mul_of_nonneg_right h.up d.le]

theorem D3 : Dsize n p^3 ≤ n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have w := (div_le_iff₀ (sq_pos_of_pos np)).mp h.small
  rw [one_mul,show Dsize n p^6 = (Dsize n p^3)^2 by ring] at w
  nlinarith only [w,np,sq_nonneg (Dsize n p^3 - n)]
theorem amp_four : Dsize n p*(n * amp n s^4) ≤ A^2 := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ np
  have e := pow_le_pow_left₀ (sq_nonneg _) h.up 2
  rw [←amp_sq h] at e
  linarith only [mul_le_mul_of_nonneg_left e d.le,
    mul_le_mul_of_nonneg_left (D3 h) (sq_nonneg A)]

theorem loc_small : Dsize n p*mu n p ≤ 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have q : (n:ℝ)*(Dsize n p*mu n p)^2 ≤ n := by
    linarith only [D3 h,congrArg (fun v => Dsize n p^2*v) (mu_sq (n:=n) (p:=p))]
  have v := le_of_mul_le_mul_left (q.trans_eq (mul_one _).symm) np
  nlinarith [sq_nonneg (Dsize n p*mu n p-1)]

theorem small_bias : s^2 * mu n p ≤ A :=
  (mul_le_mul_of_nonneg_right h.up mu_pos.le).trans (by
    rw [mul_assoc];exact mul_le_of_le_one_right (zero_le_one.trans h.Ap) (loc_small h))

end Mill

end HD44.Six
