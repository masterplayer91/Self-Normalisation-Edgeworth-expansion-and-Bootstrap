import HD44.CoreLoss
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

/- K = sqrt(k), x = sqrt(D), N = n and t is the Euclidean frequency.
   The bill is bounded by a constant times k in both ranges. -/
def bill (C t K x s : ℝ) := C*t*K*x^5*s^2

theorem lower_range (cp : 0 < c) (cn : 0 ≤ C) (kp : 0 < K)
    (xp : 0 < x) (cut : c*K*x^3 ≤ t) :
    bill C t K x (H*K^2*x^2/t^2) ≤ C*H^2*K^2/c^3 := by
  have tp := lt_of_lt_of_le (by positivity : 0 < c*K*x^3) cut
  have h := pow_le_pow_left₀ (by positivity) cut 3
  unfold bill
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ C*H^2*K^2*t by positivity)]

theorem upper_range (cn : 0 ≤ C) (kp : 1 ≤ K) (xp : 0 < x) (np : 0 < N)
    (tp : 0 ≤ t) (cut : t*K^198*x^9 ≤ A*N^2) :
    bill C t K x (H*K^6*x^2/N) ≤ C*H^2*A*K^2 := by
  have kp' : 0 < K := by linarith
  have small : t*K^11*x^9 ≤ A*N^2 := by
    refine le_trans ?_ cut
    gcongr
    · exact kp
    · norm_num
  unfold bill
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ C*H^2*K^2 by positivity)]

theorem uniform_bill (cp : 0 < c) (cn : 0 ≤ C) (kp : 1 ≤ K)
    (xp : 0 < x) (np : 0 < N) (lo : c*K*x^3 ≤ t)
    (hi : t*K^198*x^9 ≤ A*N^2)
    (rate : s = max (H*K^2*x^2/t^2) (H*K^6*x^2/N)) :
    bill C t K x s ≤ (C*H^2*max (1/c^3) A)*K^2 := by
  have kp' : 0 < K := by linarith
  have tp := lt_of_lt_of_le (by positivity : 0 < c*K*x^3) lo
  rw [rate]
  rcases le_total (H*K^2*x^2/t^2) (H*K^6*x^2/N) with h|h
  · rw [max_eq_right h]
    refine (upper_range cn kp xp np tp.le hi).trans ?_
    gcongr
    exact le_max_right ..
  · rw [max_eq_left h]
    refine (lower_range cp cn kp' xp lo).trans ?_
    rw [show C*H^2*K^2/c^3 = C*H^2*(1/c^3)*K^2 by ring]
    gcongr
    exact le_max_left ..
end Uniform
end HD44.Six
