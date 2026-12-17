import HD44.PopRetIdentity
import HD44.SingleCutoff
import HD44.FaceWave
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}


variable {x y N h : ℝ}

/-- Uniform active interaction estimate on the lower part of the upper band.
Here x is √D, K is √k, y is the radial frequency, and h counts active rows. -/
theorem below_root (cp : 0 < c) (_cn : 0 ≤ C) (kp : 1 ≤ K) (kx : K ≤ x)
    (yp : 0 < y) (an : 0 ≤ a) (cut : C ≤ c^2*x) (lo : c*K*x^3 ≤ y)
    (eq : a*y^2 ≤ C*K^3*x^4) :
    a ≤ 1 ∧ y*a^2*K ≤ C^2/c^3*K^2*x := by
  have pk : 0 < K := zero_lt_one.trans_le kp
  have xp : 0 < x := pk.trans_le kx
  have a1 : a ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos yp)
    have ck := mul_le_mul cut kx pk.le (by positivity)
    linarith only [eq,pow_le_pow_left₀ (by positivity) lo 2,
      mul_le_mul_of_nonneg_right ck (show 0 ≤ K^2*x^4 by positivity)]
  refine ⟨a1,?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < y^3 by positivity)
  have p1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) eq 2)
    (show 0 ≤ K*c^3 by positivity)
  have p2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo 3)
    (show 0 ≤ C^2*K^2*x by positivity)
  have p3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pk.le kx 2)
    (show 0 ≤ C^2*K^5*c^3*x^8 by positivity)
  linarith only [p1,p2,p3]

/-- Only k^(7/2) is needed for this interaction estimate. -/
theorem above_root (cn : 0 ≤ C) (kp : 1 ≤ K) (kx : K ≤ x)
    (yp : 0 < y) (an : 0 ≤ a) (np : 0 < N) (hn : 0 ≤ H)
    (cut : C*K^6*x^4 ≤ N) (hi : y*K^7*x^9 ≤ H*N^2)
    (eq : a*N ≤ C*K^3*x^4) :
    a ≤ 1 ∧ y*a^2*K ≤ C^2*H*K^2*x := by
  have pk : 0 < K := zero_lt_one.trans_le kp
  have xp : 0 < x := pk.trans_le kx
  have op : 1 ≤ x := kp.trans kx
  have a1 : a ≤ 1 := by
    apply le_of_mul_le_mul_right _ np
    have w : K^3 ≤ K^6 := pow_le_pow_right₀ kp (by decide)
    linarith only [eq,cut,mul_le_mul_of_nonneg_right w (show 0 ≤ C*x^4 by positivity)]
  refine ⟨a1,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
  have p1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) eq 2)
    (show 0 ≤ y*K by positivity)
  have p2 := mul_le_mul_of_nonneg_right hi (sq_nonneg C)
  have p3 := mul_le_mul_of_nonneg_right op (show 0 ≤ y*C^2*K^7*x^8 by positivity)
  have p4 := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_pow₀ kp (n:=2)) op)
    (show 0 ≤ C^2*H*N^2 by positivity)
  linarith only [p1,p2,p3,p4]

end Osc.Retain
end HD44.Six
