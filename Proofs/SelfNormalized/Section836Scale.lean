import SelfNormalized.Section836Geometry
-- The price definitions in Theorem43SingleEven (2311), Section817FitRadius (75),
-- Section817FitL1 (17,46,60,86–88), Section817FitOrthant (24–29), Section817FitNoise (79–80).
open Real
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
def decay (c:ℝ):=min (1/2) (exp (-4)*c)
def fitV (k : ℕ) (B H : ℝ) := 6*(B+1)*(1+k)*H
def fitAbsorb (a : ℝ) := (1+12/a)^6
def fitDecay (c κ : ℝ) := decay c * (κ/8)
def fitRate (a : ℝ) := a/2*(2*π)^2
def fitIntegral (k : ℕ) (a : ℝ) := fitAbsorb a * (π/fitRate a)^((k:ℝ)/2)
def fitCost (k : ℕ) (a v T : ℝ) :=
  fitIntegral k a + exp (-(a*T^2)) * fitIntegral k (v/2)
def fitAmp (k : ℕ) (v H w : ℝ) :=
  exp (v*(k*H^2)/2) * (2 * exp 1 * w)

def fitPrice (k : ℕ) (v H w c κ T U : ℝ) :=
  fitAmp k v H w * fitCost k (fitDecay c κ) v T *
    (2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2))) ^ k
def fitStripPrice (a T d : ℝ) :=
  exp (1/2) * ((√(2*π))⁻¹ * (d * √(π/a)) + exp (-a*T^2))
end OrdinaryWildThreeHalves.EvenFit
end
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}
def band (M D : ℝ) (k : ℕ) := exp (-M*k*D)

theorem band_scale (mn : 0 ≤ M) (dn : 0 ≤ D)
    (big : 24*M ≤ a*L^2) (k : ℕ) :
    0 < band M D k ∧ band M D k ≤ 1 ∧
      exp (-(a*(L*(1+(k:ℝ))*√D)^2)) ≤ (band M D k ^4)^(6+k) := by
  refine ⟨exp_pos _, exp_le_one_iff.mpr (by
    rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity)),?_⟩
  unfold band
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_pow,sq_sqrt dn]
  push_cast
  have q := mul_le_mul_of_nonneg_right big
    (show 0 ≤ (1+(k:ℝ))^2*D by positivity)
  have e : 0 ≤ M*D*(24+24*(k:ℝ)+20*(k:ℝ)^2) := by positivity
  linarith only [q,e]

theorem band_factor (ko : 1 ≤ k) (dn : 0 ≤ D) (ml : 2*(1+C) ≤ M)
    (floor : exp (-C*k*D) ≤ Y) (size : exp (-D) ≤ r) :
    √(band M D k) ≤ r*Y := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast ko
  refine le_trans ?_ (mul_le_mul size floor (exp_pos _).le ((exp_pos _).le.trans size))
  rw [← exp_add,Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  unfold band
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ml (show 0 ≤ (k:ℝ)*D by positivity),
    mul_le_mul_of_nonneg_right k1 dn]

theorem exp_size [NeZero n] [NeZero p] :
    exp (-logSize n p) ≤ logSize n p^3/n := by
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have np := zero_lt_one.trans_le no
  have le : log n ≤ logSize n p := by unfold logSize;linarith [Real.log_nonneg po]
  rw [exp_neg]
  refine le_trans ?_ (div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one n p)) np.le)
  rw [←one_div]
  exact one_div_le_one_div_of_le np (by simpa [Real.exp_log np] using Real.exp_le_exp.mpr le)
#print axioms band_scale
#print axioms band_factor
end OrdinaryWildThreeHalves.Calibration.Endpoints
