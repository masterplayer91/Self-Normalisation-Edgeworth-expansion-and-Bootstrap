import SelfNormalized.Section819CubicUniform
import SelfNormalized.Section817FitDirect

/-! The actual one-sided transform for the large-width branch. -/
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

def RealCap (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p)) (J : Fin k → Fin p)
    (x : Rows n p) (t H α : ℝ) :=
  ∀ θ : Vec k, energy θ ≤ k*H^2 →
    ‖tangentCF ν (contour θ 0) t J x‖ ≤ exp (bil (pop J P) θ θ/2) * α ^ k

theorem fit_wave_real (ν : ProbabilityMeasure ℝ) (θ y : Vec k)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) :
    let z := zRow (contour θ y) J x
    let d := dRow (contour θ y) t J x
    ‖oneWave ν (contour θ 0) t J x‖ =
      (∏ i,mg ν (z i) (d i)) := by
  intro z d
  let a := contour θ 0
  let u := zRow a J x
  let v := dRow a t J x
  have hz (i : Fin n) : (u i).im = 0 := by
    rw [proj_eq θ 0 J x i |>.2]
    simp [project]
  have hd (i : Fin n) : (v i).im = 0 := by
    simp [a,v,dRow,quadraticWave,contour,waveArgument,Complex.im_sum,Complex.mul_re,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_im]
  have eq (i : Fin n) : (u i).re = (z i).re :=
    (proj_eq θ 0 J x i).1.trans (proj_eq θ y J x i).1.symm
  have ed (i : Fin n) : (v i).re = (d i).re := by
    simp [a,v,d,dRow,quadraticWave,contour,waveArgument,Complex.re_sum,Complex.mul_re,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_re]
  have e₁ (i) : tangentWildFactor ν (u i) (v i) = (mg ν (z i) (d i) : ℂ) := by
    rw [fit_real_tangent (hz i) (hd i)];simp only [mg,tilt,eq,ed]
  change ‖∏ i,tangentWildFactor ν (u i) (v i)‖ = _
  simp only [e₁,←Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (prod_nonneg fun _ _ => integral_nonneg fun _ => exp_nonneg _)

/-- Real damping at every imaginary frequency using the actual fitted
moment generating function. Valid regardless of the fourth-order width. -/
theorem fit_direct (wgt : weightClass ν B) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k → Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ)
    {I : Finset (Fin n)} {T : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2) :
    ‖tangentCF ν (contour θ y) t J x‖ ≤
      ‖tangentCF ν (contour θ 0) t J x‖ *
      exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) := by
  have a := fit_true_product wgt gap (zRow (contour θ y) J x) (dRow (contour θ y) t J x) I
    (fun _ hi w hw => (abs_sub ..).trans (cap_at_real g tp hi w hw θ y t th ts))
  rw [←fit_wave_real ν θ y J x t] at a
  simp_rw [(fun i => (proj_eq θ y J x i).2)] at a
  rw [tangent_eq,tangent_eq,norm_mul,norm_mul,correction_eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left (a.trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (contract_energy g tp y) (by have := exp_pos (-4:ℝ); nlinarith))) (norm_nonneg _)

theorem large_positive {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : ScalarGap ν c) (J : Fin k ↪ Fin p)
    (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T H h : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h)  (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t H α) :
    |fitOrthant ν J x t v q| ≤
      fitPrice k v H (α^k) c κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let F := R⁻¹
  let W := α^k
  let C := fitAmp k v H W
  let a := fitDecay c κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos cp kp
  have wn : 0 ≤ W := pow_nonneg (zero_le_one.trans a1) k
  have cn : 0 ≤ C := by unfold C fitAmp; positivity
  have en : 0 ≤ C * fitCost k a v T := by
    unfold fitCost fitIntegral fitRate fitAbsorb a
    positivity
  have rs (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp := population_block_inverse_spectrum P data kp up J
  have tc := fit_trial_cont J x t
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : SelfNormalized.GaussianOrthant.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have delta := fit_delta_L1 k ap vp T
  unfold fitOrthant fitPrice
  have nz : (∫ y in orthant q, smDens (fitProb ν n) (fun _=>0) (fitTrial J x t) v y)=0:=by
    simp [smDens]
  rw [←sub_zero (∫ y in orthant q, smDens (fitProb ν n) (fun _=>1) (fitTrial J x t) v y),←nz]
  refine smoothed_orthant_comparison (fitProb ν n) (fitProb ν n)
    (fun _ => 1) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable
    (fun _=>0) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable hv R F rs sp.2.2.1 sp.2.1
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le) up.le kp
    (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2)
    (fun z => (population_block_spectrum P data J z).2)
    (fun z => (population_block_spectrum P data J z).1)
    q h _ ht en Q qeq (fun θ _ => fit_sign_integrable wgt (by fun_prop) 1)
    (fun θ _ => by simp) (fun _ ξ => C*fitDelta a T ξ) ?_ ?_ ?_
  · intro θ he ξ
    simp_rw [fit_contour θ ξ]
    simp only [Complex.ofReal_zero,zero_mul,integral_zero,sub_zero]
    rw [fit_transform]
    let y:=fitFreq ξ
    have ee: exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) ≤ fade c κ T y := by
      unfold fade decay
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
        (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))))
    have d:=fit_direct wgt cp gap J x θ y t g tp (he.trans eT) ts
    have r:=d.trans (mul_le_mul (cap θ (he.trans eH)) ee (exp_nonneg _)
      (mul_nonneg (exp_nonneg _) wn))
    have g₁: 1≤2*exp 1:=by linarith [one_le_exp (by norm_num:(0:ℝ)≤1)]
    have g₂: 1≤(1+energy y)^6:=one_le_pow₀ (le_add_of_nonneg_right (e_non _))
    have bd: α^k*fade c κ T y ≤ 2*exp 1*W*fitDelta (fitDecay c κ) T ξ:=by
      rw [← fit_delta_eq]
      exact mul_le_mul (le_mul_of_one_le_left wn g₁)
        (le_mul_of_one_le_left (exp_nonneg _) g₂) (exp_nonneg _) (mul_nonneg (zero_le_one.trans g₁) wn)
    refine r.trans ?_
    rw [mul_assoc (exp _)]
    refine (mul_le_mul_of_nonneg_left bd (exp_nonneg _)).trans ?_
    unfold C fitAmp Q a
    rw [mul_assoc (exp (_ * _ / 2))]
    exact fit_compensate v.2 (he.trans eH) (by unfold fitDelta;positivity)
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn

theorem large_raw [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c) (J : Fin k ↪ Fin p)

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
    let z := m*k*logSize n p
    fitRawOrthant ν J x t q ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        α^k *
          gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q +
       fitNoise k (fitDecay c κ) 0 z := by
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
  have e0:=large_positive data wgt kp up cp gap J x t (design_ok x good J hk keep) tp
    (fit_variance_pos Z).ne' q ht ts eH (eH.trans th) a1 cap
  have s:=e0.trans (mul_le_mul_of_nonneg_right (fit_price_bound dn zd (pow_nonneg (zero_le_one.trans a1) k) kp up cp k1 td)
    (by unfold gaussianOrthantMass;exact div_nonneg (integral_nonneg fun _=>exp_nonneg _) (integral_nonneg fun _=>exp_nonneg _)))
  have id : (fitVariance Z:ℝ)/d^2 = exp (-(2*Z)) := by
    change exp (-(4*Z))/exp (-Z)^2 = _
    rw [←Real.exp_nat_mul,←Real.exp_sub]
    congr 1; norm_num;ring
  have lim : exp (-(fitDecay c κ)*T^2) ≤ exp (-Z) := by
    have zn := dn.trans zd
    apply exp_le_exp.mpr
    linarith only [td,mul_le_mul_of_nonneg_right k1' zn,zn]
  simp only [id] at n1
  have n1' := n1.trans (add_le_add_right (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left lim _) (exp_nonneg _)) (Nat.cast_nonneg k))) _)
  have l:=(le_abs_self _).trans n1'
  have r:=(le_abs_self _).trans s
  unfold fitNoise
  unfold d at l
  simp only [zero_mul,add_zero]
  linarith only [l,r]

end OrdinaryWildThreeHalves.EvenFit.One
end
