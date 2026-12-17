import SelfNormalized.Section819OneOrthant
import SelfNormalized.Section819CubicSigned

/-! A retained one-sided comparison at a specified threshold, first with
the Fourier smoothing variance and then for the actual orthant. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811

open WildOrthantGeometry (bil)
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

theorem fit_uniform [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (match3 : Matches ν) (kp : 0 < κ)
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
        (4*width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x) *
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
  have e0 := fit_orthant data wgt bn match3 kp up cp gap J A fac x t (design_ok x good J hk keep) tp
    (fit_variance_pos Z).ne' q ht hH sh ts eH (eH.trans th) sm
  refine e0.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [show 6*(B+1)*L*(1+k)*√(logSize n p) = fitV k B (L*√D) by unfold fitV D;ring]
    exact fit_price_bound dn zd (mul_nonneg (by norm_num) (width_nn ..)) kp up cp k1 td
  · unfold gaussianOrthantMass
    exact div_nonneg (integral_nonneg fun _ => exp_nonneg _) (integral_nonneg fun _ => exp_nonneg _)


theorem fit_unsmoothed [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (match3 : Matches ν) (kp : 0 < κ)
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
    let z := m*k*logSize n p
    |fitRawOrthant ν J x t q - signedRawOrthant P A J x t q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        (4*width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x) *
          gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q +
       fitNoise k (fitDecay c κ) (fitSignedNorm P A J x t) z := by
  intro z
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

  let v := fitVariance Z
  let d := exp (-Z)
  have n1 := fit_desmooth data wgt kp cp gap J x t (design_ok x good J hk keep) tp
    ts q (show 0 < d from exp_pos _) (fit_variance_pos Z).ne'
  have n2 := fit_signed_desmooth data A J fac x t q
    (show 0 < d from exp_pos _) (fit_variance_pos Z).ne'
  have s := fit_uniform data wgt bn match3 kp up cp gap J A fac x t ap m1 good hk keep ru
    small₁ small₂ q ht hH sh eH sm
  have id : (fitVariance Z:ℝ)/d^2 = exp (-(2*Z)) := by
    change exp (-(4*Z))/exp (-Z)^2 = _
    rw [←Real.exp_nat_mul,←Real.exp_sub]
    congr 1; norm_num;ring
  have lim : exp (-(fitDecay c κ)*T^2) ≤ exp (-Z) := by
    have zn := dn.trans zd
    apply exp_le_exp.mpr
    linarith only [td,mul_le_mul_of_nonneg_right k1' zn,zn]
  simp only [id] at n1 n2
  have n1' := n1.trans (add_le_add_right (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left lim _) (exp_nonneg _)) (Nat.cast_nonneg k))) _)
  have b := abs_sub_le (fitRawOrthant ν J x t q) (fitOrthant ν J x t v q)
    (signedRawOrthant P A J x t q)
  have bb := abs_sub_le (fitOrthant ν J x t v q) (signedOrthant P A J x t v q)
    (signedRawOrthant P A J x t q)
  rw [abs_sub_comm (signedOrthant ..)] at bb
  refine b.trans ((add_le_add n1' (bb.trans (add_le_add s n2))).trans_eq ?_)
  change _ = _ + fitNoise k (fitDecay c κ) (fitSignedNorm P A J x t) Z
  unfold fitNoise d
  ring


end OrdinaryWildThreeHalves.EvenFit.One
end
