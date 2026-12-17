import SelfNormalized.Section817FitOrthant
import SelfNormalized.Section817FitCost

/-! Retained intersections at arbitrary endpoints. The Gaussian cost is
uniform in dimension and sample size after charging a geometric factor
per coordinate. The noise variance may be exponentially small in kD. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

def fitMult (a : ℝ) := 2 * exp 1 * (fitAbsorb a + 25^6)
def fitBasis (L a κ U : ℝ) :=
  exp (L^2/2) * (1+√(π / fitRate a)) *
    (2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2)))

theorem fit_geometric {a T Z : ℝ} (ap : 0 < a) (zn : 0 ≤ Z) (k1 : 1 ≤ k)
    (td : 26*k*Z ≤ a*T^2) :
    fitCost k a (fitVariance Z) T ≤
      (fitAbsorb a + 25^6) * (1+√(π / fitRate a))^k := by
  refine (fit_high_cost zn k1 td).trans ?_
  have rp : 0 < fitRate a := by unfold fitRate;positivity
  have p : 0 ≤ π / fitRate a := by positivity
  have e : (π / fitRate a)^((k:ℝ)/2) = (√(π / fitRate a))^k := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast p]
    congr 1;ring
  rw [fitIntegral,e,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) k) (by unfold fitAbsorb; positivity))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (sqrt_nonneg _))))

theorem fit_smoothing_cap {Z D : ℝ} (dn : 0 ≤ D) (zd : D ≤ Z) (k : ℕ) (L : ℝ) :
    exp ((fitVariance Z:ℝ)*(k*(L*√D)^2)/2) ≤ exp (L^2/2)^k := by
  have m : (fitVariance Z:ℝ) * D ≤ 1 := by
    have e : (fitVariance Z:ℝ)*exp (4*Z) = 1 := by
      change exp (-(4*Z))*exp (4*Z) = 1
      rw [←exp_add,neg_add_cancel,exp_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (4*Z)] : D ≤ exp (4*Z))
      (fitVariance Z).2).trans_eq e
  rw [←Real.exp_nat_mul,mul_pow,sq_sqrt dn]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ (k:ℝ)*L^2 by positivity)]

theorem fit_price_bound {Z D T w L : ℝ} (dn : 0 ≤ D) (zd : D ≤ Z) (wn : 0 ≤ w)
    (kp : 0 < κ) (up : 0 < U) (cp : 0 < c) (k1 : 1 ≤ k)
    (td : 26*k*Z ≤ fitDecay c κ*T^2) :
    fitPrice k (fitVariance Z) (L*√D) w c κ T U ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k * w := by
  have hn := fit_geometric (fit_decay_pos cp kp) (dn.trans zd) k1 td
  have nn : 0 ≤ fitCost k (fitDecay c κ) (fitVariance Z) T := by
    have := fit_decay_pos cp kp
    have v : 0 < (fitVariance Z:ℝ) := exp_pos _
    unfold fitCost fitIntegral fitAbsorb fitRate
    positivity
  unfold fitPrice fitAmp
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (fit_smoothing_cap dn zd k L)
      (by positivity : 0 ≤ 2*exp 1*w)) hn nn (by positivity)) (by positivity)).trans_eq ?_
  unfold fitMult fitBasis
  simp only [mul_pow]
  ring

/-- Uniform retained estimate. The two small-rate inequalities are
constant multiples of D^(3/2)/√n ≤ a positive constant. -/
theorem fit_uniform [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c) (J : Fin k ↪ Fin p)
    (A : Fin k → Vec p) (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) {b C L m h : ℝ} (ap : 0 < C) (m1 : 1 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (hk : k ∈ Finset.Icc 1 (truncOrder (rate n p))) (keep : ∀ j,x ∉ omittedColumn b (J j))
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h)
    (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*(L*√(logSize n p))^2)
    (sm : width (fitV k B (L*√(logSize n p))) (pop J P) J x ≤ 1/16) :
    let v := fitVariance (m*k*logSize n p)
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x *
          gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  intro v
  let D := logSize n p
  let T := retFreq n k C B
  let Z := m*k*D
  have dn : 0 ≤ D := zero_le_one.trans (logSize_ge_one n p)
  have tp : 0 < T := freq_pos ap bn
  obtain ⟨k1,ku⟩ := Finset.mem_Icc.mp hk
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have zd : D ≤ Z := le_mul_of_one_le_left dn (one_le_mul_of_one_le_of_one_le m1 k1')
  have e := fit_freq_dominates ap.le bn (by positivity) k1 ku ru small₁
  have td : 26*k*Z ≤ fitDecay c κ*T^2 := by
    unfold Z D T; linarith only [e]
  have r := fit_freq_dominates ap.le bn (by positivity) k1 ku ru small₂
  have th : (k:ℝ)*(L*√D)^2 ≤ (T/2)^2 := by
    rw [mul_pow,sq_sqrt dn]
    have kh : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    change 4*L^2*(k:ℝ)^2*D ≤ 1*T^2 at r
    linarith only [r,mul_le_mul_of_nonneg_left kh (show 0 ≤ L^2*D by positivity)]
  have ts : |t| ≤ T/2 := by
    refine sh.trans ((sq_le_sq₀ (zero_le_one.trans hH) (by positivity)).mp ?_)
    exact (le_mul_of_one_le_left (sq_nonneg _) k1').trans th
  have e0 := fit_orthant data wgt bn kp up cp gap J A fac x t (design_ok x good J hk keep) tp
    (fit_variance_pos Z).ne' q ht hH sh ts eH (eH.trans th) sm
  refine e0.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [show 6*(B+1)*L*(1+k)*√(logSize n p) = fitV k B (L*√D) by unfold fitV D;ring]
    exact fit_price_bound dn zd (width_nn ..) kp up cp k1 td
  · unfold gaussianOrthantMass
    exact div_nonneg (integral_nonneg fun _ => exp_nonneg _) (integral_nonneg fun _ => exp_nonneg _)

end OrdinaryWildThreeHalves.EvenFit
end
