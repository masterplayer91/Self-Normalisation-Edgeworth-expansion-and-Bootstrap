import SelfNormalized.Section818LargeOrthant
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

theorem large_uniform [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t (L*√(logSize n p)) α) :
    let v := fitVariance (m*k*logSize n p)
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        (49*α^k*width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x) *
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
  have e0 := large_orthant data wgt bn kp up cp gap J A fac x t (design_ok x good J hk keep) tp
    (fit_variance_pos Z).ne' q ht hH sh ts eH (eH.trans th) a1 cap
  refine e0.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [show 6*(B+1)*L*(1+k)*√(logSize n p) = fitV k B (L*√D) by unfold fitV D;ring]
    exact fit_price_bound dn zd (mul_nonneg (by have := zero_le_one.trans a1;positivity) (width_nn ..)) kp up cp k1 td
  · unfold gaussianOrthantMass
    exact div_nonneg (integral_nonneg fun _ => exp_nonneg _) (integral_nonneg fun _ => exp_nonneg _)


end OrdinaryWildThreeHalves.EvenFit
end
