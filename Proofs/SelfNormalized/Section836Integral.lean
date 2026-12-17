import SelfNormalized.Section836Scale
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}

def radial (a : ℝ) := √(π/fitRate a)

theorem radial_id (ap : 0 < a) (k : ℕ) :
    fitIntegral k a = fitAbsorb a * radial a ^ k := by
  have h : 0 ≤ π/fitRate a := by unfold fitRate; positivity
  unfold fitIntegral radial
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast h]
  rw [show 1/(2:ℝ)*k = (k:ℝ)/2 by ring]

theorem radial_noise (vp : 0 < v) (vu : v ≤ 1) (k : ℕ) :
    v^(6+k)*fitIntegral k (v/2) ≤ 25^6 * (√(1/π))^k := by
  have t : 0 < π := Real.pi_pos
  have absb : v*(1+12/(v/2)) ≤ 25 := by
    rw [show v*(1+12/(v/2)) = v+24 by field_simp;ring]
    linarith
  have r : v*radial (v/2) ≤ √(1/π) := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold radial fitRate
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    rw [show v^2*(π/(v/2/2*(2*π)^2)) = v/π by field_simp;ring]
    exact div_le_div_of_nonneg_right vu t.le
  rw [radial_id (by positivity),fitAbsorb,pow_add]
  refine le_trans ?_ (mul_le_mul
    (pow_le_pow_left₀ (by positivity) absb 6)
    (pow_le_pow_left₀ (by unfold radial;positivity) r k)
    (by unfold radial;positivity) (by positivity))
  rw [mul_pow,mul_pow v (radial (v/2))]
  exact le_of_eq (by ring)

def costBase (a : ℝ) :=
  (1+fitAbsorb a+25^6)*(1+radial a+√(1/π))

theorem integral_bound (ap : 0 < a) (vp : 0 < v) (vu : v ≤ 1)
    (ko : 1 ≤ k) (drop : exp (-(a*T^2)) ≤ v^(6+k)) :
    fitCost k a v T ≤ (costBase a)^k := by
  have f : 0 ≤ fitAbsorb a := by unfold fitAbsorb;positivity
  have r : 0 ≤ radial a := sqrt_nonneg _
  let W := 1+radial a+√(1/π)
  have wl : radial a ≤ W := by unfold W; linarith [sqrt_nonneg (1/π)]
  have wr : √(1/π) ≤ W := by unfold W; linarith
  have i : 0 ≤ fitIntegral k (v/2) := by
    rw [radial_id (by positivity)]
    unfold fitAbsorb radial;positivity
  unfold fitCost
  rw [radial_id ap]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r wl k) f)
    (((mul_le_mul_of_nonneg_right drop i).trans (radial_noise vp vu k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) wr k) (by positivity)))).trans ?_
  unfold costBase
  rw [← add_mul,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (r.trans wl) _)
  have g : 1 ≤ 1+fitAbsorb a+25^6 := by linarith
  exact le_trans (b:=(1+fitAbsorb a+25^6)^1) (by rw [pow_one];linarith)
    (pow_le_pow_right₀ g ko)
#print axioms integral_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
