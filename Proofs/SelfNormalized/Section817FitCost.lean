import SelfNormalized.Section817FitL1

/-! In the retained range the high-frequency price is uniform even for
smoothing variance exp(-4D). The only sample-size restriction here is the
nontrivial part of the rate bound. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def fitVariance (D : ℝ) : ℝ≥0 := ⟨exp (-(4*D)),exp_nonneg _⟩

theorem fit_variance_pos (D : ℝ) : 0 < fitVariance D :=
  show 0 < exp (-(4*D)) from exp_pos _

theorem fit_high_integral (k : ℕ) {D : ℝ} (dn : 0 ≤ D) :
    fitIntegral k ((fitVariance D : ℝ)/2) ≤ 25^6 * exp ((24+2*k)*D) := by
  let v := (fitVariance D:ℝ)
  have vp : 0 < v := exp_pos _
  have e : v*exp (4*D) = 1 := by
    change exp (-(4*D))*exp (4*D) = 1
    rw [←exp_add,neg_add_cancel,exp_zero]
  have u : 1 ≤ exp (4*D) := one_le_exp (by positivity)
  have vp2 : 1+12/(v/2) ≤ 25*exp (4*D) := by
    rw [show 12/(v/2) = 24*exp (4*D) by
      apply (div_eq_iff (by positivity : v/2 ≠ 0)).mpr
      linarith only [e]]
    linarith
  have h : π / fitRate (v/2) ≤ exp (4*D) := by
    apply (div_le_iff₀ (by unfold fitRate; positivity : 0 < fitRate (v/2))).mpr
    rw [show exp (4*D) * fitRate (v/2) = π^2 by unfold fitRate;linarith only [congrArg (fun t => t*π^2) e]]
    nlinarith [Real.two_le_pi]
  have low := pow_le_pow_left₀ (by positivity) vp2 6
  have high := Real.rpow_le_rpow (by unfold fitRate; positivity) h (by positivity : 0 ≤ (k:ℝ)/2)
  refine (mul_le_mul low high (by unfold fitRate;positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, ←Real.exp_nat_mul,←Real.exp_mul,mul_assoc,←Real.exp_add]
  congr 2
  norm_num;ring

theorem fit_high_cost {D T a : ℝ} (dn : 0 ≤ D) (k1 : 1 ≤ k)
    (td : 26*k*D ≤ a*T^2) :
    fitCost k a (fitVariance D) T ≤ fitIntegral k a + 25^6 := by
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have m : exp (-(a*T^2))*exp ((24+2*k)*D) ≤ 1 := by
    rw [←exp_add]
    exact exp_le_one_iff.mpr (by linarith only [td,mul_le_mul_of_nonneg_right k1' dn])
  unfold fitCost
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left (fit_high_integral k dn) (exp_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) m

theorem fit_freq_dominates [NeZero n] [NeZero p] {A a L : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B)
    (ln : 0 ≤ L) (k1 : 1 ≤ k) (ku : k ≤ truncOrder (rate n p)) (ru : rate n p ≤ 1)
    (sm : L*4*(retFreqScale A B)^2 * uniformOrderConstant * rate n p ≤ a) :
    L*(k:ℝ)^2*logSize n p ≤ a*(retFreq n k A B)^2 := by
  let D := logSize n p
  let r := rate n p
  let F := retFreqScale A B
  have fp : 0 < F := by unfold F retFreqScale; positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dn : 0 ≤ D := by linarith
  have rn : 0 ≤ r := by unfold r rate; positivity
  have ks := (crossing_order_absorption ku k1 ru).1
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have lk : (k:ℝ)^2*((k:ℝ)+1)^2 ≤ 4*(k:ℝ)^4 := by
    have b := pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)+1 ≤ 2*k) 2
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg (k:ℝ))).trans_eq (by ring)
  have ds : D/(n:ℝ) ≤ r^2 := by
    rw [show r^2 = D^3/(n:ℝ) from rate_squared]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_right₀ d1 (by decide : 1 ≤ 3)) np.le
  have b : L*(k:ℝ)^2*D*(F*((k:ℝ)+1))^2/n ≤ a := by
    calc
      _ = (L*F^2) * (((k:ℝ)^2*((k:ℝ)+1)^2) * (D/n)) := by ring
      _ ≤ (L*F^2) * ((4*k^4) * r^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul lk ds (by positivity) (by positivity)) (by positivity)
      _ = (L*4*F^2) * ((k:ℝ)^4*r) * r := by ring
      _ ≤ L*4*F^2 * uniformOrderConstant * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ks (by positivity)) rn
      _ ≤ a := sm
  change L*(k:ℝ)^2*D ≤ a*(√(n:ℝ)/(F*((k:ℝ)+1)))^2
  rw [div_pow,sq_sqrt np.le,←mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀ np).mp b)

end OrdinaryWildThreeHalves.EvenFit
end
