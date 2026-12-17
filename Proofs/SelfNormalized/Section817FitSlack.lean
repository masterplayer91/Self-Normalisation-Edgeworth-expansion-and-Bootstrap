import SelfNormalized.Section817FitNorm
import SelfNormalized.Section817FitSum

/-! The absolute noise errors sum over all orientations and subsets
at the same D³/n scale. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def fitStripConst (a : ℝ) := exp (1/2) * ((√(2*π))⁻¹*√(π/a) + 1)
def fitNoiseConst (a κ : ℝ) := (√(fitStripConst a) + 1) +
  fitNormBase κ * (√(2/√(2*π)) + 1)

theorem fit_noise_const_nn (a κ : ℝ) : 0 ≤ fitNoiseConst a κ := by
  unfold fitNoiseConst fitNormBase; positivity

theorem fit_noise_root {a Z : ℝ} (an : 0 ≤ a) (k1 : 1 ≤ k) :
    √((k:ℝ)*(a*exp (-Z))) ≤ √a * (k*exp (-Z/2)) := by
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt an,mul_pow,←Real.exp_nat_mul,
    show ((2:ℕ):ℝ) * (-Z/2) = -Z by norm_num;ring]
  have k2 : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right k2 (show 0 ≤ a*exp (-Z) by positivity)).trans_eq (by ring)

theorem fit_noise_price [NeZero p] (a κ : ℝ) {N Z : ℝ} (zn : 0 ≤ Z)
    (_nn : 0 ≤ N) (ub : N ≤ fitNormBase κ * (p:ℝ)^3)
    (k1 : 1 ≤ k) (ku : k ≤ p) :
    fitNoise k a N Z ≤ fitNoiseConst a κ * ((p:ℝ)^4 * exp (-Z/2)) := by
  have q := fit_noise_root (Z:=Z) (by unfold fitStripConst; positivity : 0 ≤ fitStripConst a) k1
  have l := fit_noise_root (Z:=Z) (by positivity : 0 ≤ 2/√(2*π)) k1
  have e := exp_le_exp.mpr (by linarith : -(2*Z) ≤ -Z/2)
  have t := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)
  have s : 2 * exp (-Z) / √(2*π) = (2/√(2*π))*exp (-Z) := by ring
  have r : exp (1/2) * ((√(2*π))⁻¹ * (exp (-Z) * √(π/a)) + exp (-Z)) =
      fitStripConst a * exp (-Z) := by unfold fitStripConst;ring
  unfold fitNoise
  rw [s,r]
  have hk : (k:ℝ) ≤ (p:ℝ) := by exact_mod_cast ku
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have z := exp_nonneg (-Z/2)
  have u : (k:ℝ) ≤ (p:ℝ)^4 := hk.trans (by simpa using pow_le_pow_right₀ p1 (by decide : 1 ≤ 4))
  refine (add_le_add (add_le_add q t)
    (mul_le_mul ub (add_le_add l t) (by positivity) (by unfold fitNormBase;positivity))).trans ?_
  have v := mul_le_mul_of_nonneg_right u z
  have w := mul_le_mul_of_nonneg_right hk z
  have m := mul_le_mul_of_nonneg_left v (sqrt_nonneg (fitStripConst a))
  have f := mul_le_mul_of_nonneg_left w (sqrt_nonneg (2/√(2*π)))
  have d := mul_le_mul_of_nonneg_left (add_le_add f w)
    (show 0 ≤ fitNormBase κ * (p:ℝ)^3 by unfold fitNormBase; positivity)
  unfold fitNoiseConst
  linarith only [v,m,d]

theorem fit_noise_slack [NeZero n] [NeZero p] {a m N : ℝ}
    (hm : 12 ≤ m) (nn : 0 ≤ N) (ub : N ≤ fitNormBase κ * (p:ℝ)^3)
    (k1 : 1 ≤ k) (ku : k ≤ p) :
    fitNoise k a N (m*k*logSize n p) ≤ fitNoiseConst a κ * rate n p^2 *
      ((exp (logSize n p))^k)⁻¹ := by
  let D := logSize n p
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dn : 0 ≤ D := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have kD : D ≤ k*D := le_mul_of_one_le_left dn k1'
  have lp : log p ≤ D := by unfold D logSize;linarith [Real.log_natCast_nonneg n]
  have ln : log n ≤ D := by unfold D logSize;linarith [Real.log_natCast_nonneg p]
  have u : (p:ℝ)^4*exp (-(m*k*D)/2) ≤ 1/(n:ℝ)*(exp D ^ k)⁻¹ := by
    rw [show (p:ℝ)^4 = exp (4*log p) by
          simpa [exp_log pp] using (Real.exp_nat_mul (log p) 4).symm,
        show 1/(n:ℝ) = exp (-log n) by rw [exp_neg,exp_log np,one_div],
        ←Real.exp_nat_mul,←exp_neg,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ)*D by positivity),kD,lp,ln]
  have b : 1/(n:ℝ) ≤ rate n p^2 := by
    rw [rate_squared]
    exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  refine (fit_noise_price a κ (by unfold logSize; have := logSize_ge_one n p; unfold logSize at this; positivity)
    nn ub k1 ku).trans ?_
  rw [mul_assoc (fitNoiseConst a κ)]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right b (by positivity)))
    (fit_noise_const_nn ..)

theorem fit_subset_sum [NeZero n] [NeZero p] :
    (∑ J : Finset (Fin p), (2:ℝ)^J.card*((exp (logSize n p))^J.card)⁻¹) ≤ exp 1 := by
  refine subset_slack_sum p (by norm_num) (exp_pos _) ?_
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [logSize,exp_add,exp_log pp,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1+log n),Real.log_natCast_nonneg n]) pp.le

end OrdinaryWildThreeHalves.EvenFit
end
