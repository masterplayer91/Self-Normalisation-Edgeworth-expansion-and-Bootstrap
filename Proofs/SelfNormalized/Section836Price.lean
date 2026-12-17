import SelfNormalized.Section836Integral
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}
def tiltBase (U κ : ℝ) :=
  2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2))
def fourierBase (U κ c A : ℝ) := exp (A/2)*costBase (fitDecay c κ)*tiltBase U κ

theorem damp_height (ko : 1 ≤ k) (dn : 0 ≤ D) (mo : 1 ≤ M) :
    (band M D k)^4*D ≤ 1 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast ko
  have h := one_le_mul_of_one_le_of_one_le mo k1
  unfold band
  rw [←Real.exp_nat_mul,neg_mul,neg_mul,mul_neg,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  refine le_trans ?_ (add_one_le_exp _)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h dn,dn]

theorem fitted_price (ko : 1 ≤ k) (dn : 0 ≤ D) (mo : 1 ≤ M)
    (big : 24*M ≤ fitDecay c κ*L^2) (cp : 0 < c) (kp : 0 < κ)
    (wn : 0 ≤ w) (an : 0 ≤ A) (hh : H^2 ≤ A*D) (U : ℝ) :
    fitPrice k (band M D k ^4) H w c κ (L*(1+k)*√D) U ≤
      2*exp 1*w*fourierBase U κ c A ^k := by
  have ap : 0 < fitDecay c κ := by unfold fitDecay decay;positivity
  obtain ⟨dp,du,drop⟩ := band_scale (zero_le_one.trans mo) dn big k
  have sn := pow_le_one₀ dp.le du (n:=4)
  have h := integral_bound ap (by positivity) sn ko drop
  have amp : exp ((band M D k)^4*(k*H^2)/2) ≤ exp (A/2)^k := by
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    have q := mul_le_mul_of_nonneg_left hh (show 0 ≤ (band M D k)^4 by positivity)
    have u := mul_le_mul_of_nonneg_left (damp_height ko dn mo) an
    have y : (band M D k)^4*H^2 ≤ A := by linarith only [q,u]
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) k)]
  have cn : 0 ≤ fitCost k (fitDecay c κ) (band M D k^4) (L*(1+k)*√D) := by
    unfold fitCost fitIntegral fitAbsorb fitRate;positivity
  have u := mul_le_mul (mul_le_mul_of_nonneg_right amp
    (show 0 ≤ 2*exp 1*w by positivity)) h cn (by positivity)
  exact (mul_le_mul_of_nonneg_right u (pow_nonneg
    (show 0 ≤ tiltBase U κ by unfold tiltBase;positivity) k)).trans_eq (by
      unfold fourierBase;rw [mul_pow,mul_pow];ring)

#print axioms fitted_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
