import SelfNormalized.Section819CubicPrice
import SelfNormalized.Section819CubicRaw
import SelfNormalized.Section819CubicSlack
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

theorem fit_response_large [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (bn : 0 ≤ B) (kp : 0 < κ)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) (T : ℝ) {H : ℝ}
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (lg : 1/16 ≤ width (fitV k B H) (pop J P) J x) :
    ‖response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (84 * width (fitV k B H) (pop J P) J x *
        ((1+energy y)^6 * fade c κ T y)) := by
  let R := pop J P
  let a := contour θ y
  let V := fitV k B H
  let W := width V R J x
  let r := 1+energy y
  have rl : 1 ≤ r := le_add_of_nonneg_right (e_non y)
  have t0 := rad_pos a t
  have rb : tangentRadius a t ≤ V*r := (le_mul_of_one_le_left t0
    (by linarith : 1 ≤ B+1)).trans (fit_radius_scaled θ y t bn hH eh sh)
  have q := (quad_sq a t (raw J x - R)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 rb 4) (total_nn _))
  have aux : (V*r)^4 * total (raw J x-R) ≤ width (V*r) R J x := by
    have bp := block_nn J x
    have hp := fourth_nn k (V*r)
    have fn : 0 ≤ fourthCoef k (V*r)/n*blockFourth J x := by positivity
    have tn := total_nn (raw J x-R)
    have en := mul_nonneg (sq_nonneg (V*r)) (e_non (av J x))
    unfold width
    exact (show ∀ a b l s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ l^2*s →
        l^4*b ≤ a + (2+16*l^4)*b + 16*l^2*s from by
        intro a b l s m n q
        linarith only [m,n,q,mul_nonneg (show 0 ≤ l^4 by positivity) n]) _ _ _ _ fn tn en
  have w := q.trans (aux.trans (fit_width_scale R J x rl V))
  have lo : 1/16 ≤ r^6*W := lg.trans (le_mul_of_one_le_left (width_nn ..) (one_le_pow₀ rl))
  have size : ‖1+quad a t (raw J x-R)‖ ≤ 33 * (r^6*W) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_one]
    change ‖quad a t (raw J x-R)‖^2 ≤ r^6*W at w
    exact (show ∀ x y : ℝ, x^2 ≤ y → 1/16 ≤ y → 1+x ≤ 33*y from by
      intro x y b l; nlinarith [sq_nonneg (x-1/2)]) _ _ w lo
  have ga : ‖gaussian a t R‖ ≤ exp (bil R θ θ/2)*fade c κ T y := by
    rw [gaussian,Complex.exp_add,norm_mul,correction_eq,
      ←fit_gaussian_real θ t R (pop_diag data J),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Complex.norm_exp,Complex.norm_exp,fade,←exp_add,pop_phase]
    apply exp_le_exp.mpr
    have low : κ*energy y ≤ bil R y y := (population_block_spectrum P data J y).1
    have q1 := mul_le_mul (min_le_left (1/2:ℝ) (exp (-4)*c)) (mul_le_mul_of_nonneg_left
      (min_le_right (T^2) (energy y)) (show 0 ≤ κ/8 by positivity))
      (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))) (by norm_num)
    unfold decay
    linarith only [q1,low,mul_nonneg kp.le (e_non y)]
  have skew_bound : ‖skewSum a t J x‖ ≤ 33*(r^6*W) := by
    have s := skew_unconditional a t R (pop_diag data J) J x rb
    refine s.trans ((add_le_add_left (fit_width_scale R J x rl V) _).trans ?_)
    change 2+r^6*W ≤ _
    exact (show ∀ u : ℝ, 1/16 ≤ u → 2+u ≤ 33*u from by intro u h;linarith only [h]) _ lo
  have both : ‖1+quad a t (raw J x-R)+skewSum a t J x‖ ≤ 84*(r^6*W) := by
    refine (norm_add_le ..).trans ?_
    exact (add_le_add size skew_bound).trans ((show ∀ u : ℝ, 1/16 ≤ u → 33*u+33*u ≤ 84*u from by intro u h;linarith only [h]) _ lo)
  rw [response,norm_mul]
  exact (mul_le_mul ga both (norm_nonneg _) (by unfold fade; positivity)).trans_eq
    (by unfold r W V R; ring)

/-- Large-width deficit at a frequency. Only the first term requires
additional control of the actual multiplier moment generating function. -/
theorem fit_large [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (lg : 1/16 ≤ width (fitV k B H) (pop J P) J x) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      ‖tangentCF ν (contour θ 0) t J x‖ *
        exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) +
      exp (bil (pop J P) θ θ/2) * (84 * width (fitV k B H) (pop J P) J x *
        ((1+energy y)^6 * fade c κ T y)) :=
  (norm_sub_le ..).trans (add_le_add (fit_direct wgt cp gap J x θ y t g tp th ts)
    (fit_response_large (c:=c) data bn kp J x θ y t T hH eh sh lg))

theorem large_relative [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (match3 : Matches ν) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H α : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (ap : 1 ≤ α) (cap: RealCap ν P J x t H α) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (2 * exp 1 * (100 * α^k * width (fitV k B H) (pop J P) J x) *
        ((1+energy y)^6 * fade c κ T y)) := by
  let W := width (fitV k B H) (pop J P) J x
  have wn : 0 ≤ W := width_nn ..
  have ak : 1 ≤ α ^ k := one_le_pow₀ ap
  have m1 : 4 ≤ 100 * α ^ k := by linarith
  have e1 : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have E := exp_nonneg (bil (pop J P) θ θ/2)
  have N : 0 ≤ fade c κ T y := exp_nonneg _
  have R : 1 ≤ (1+energy y)^6 := one_le_pow₀ (le_add_of_nonneg_right (e_non y))
  by_cases sm : W ≤ 1/16
  · refine (fit_relative data wgt bn match3 kp cp gap J x θ y t g tp th ts hH eh sh sm).trans ?_
    gcongr
  have lg := le_of_not_ge sm
  have price := fit_large data wgt bn kp cp gap J x θ y t g tp th ts hH eh sh lg
  have fee : exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) ≤ fade c κ T y := by
    unfold fade decay
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
      (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))))
  have at0 := cap θ eh
  have a0 := (mul_le_mul at0 fee (exp_nonneg _) ((norm_nonneg _).trans at0))
  refine price.trans ((add_le_add_right a0 _).trans ?_)
  have q : α^k ≤ (16 * α^k * W) * (1+energy y)^6 := by
    refine le_trans (b:=16*α^k*W) ?_ (le_mul_of_one_le_right (by positivity) R)
    linarith only [mul_le_mul_of_nonneg_left lg (zero_le_one.trans ak)]
  rw [mul_assoc (exp _), ←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ E
  rw [←mul_assoc (84 * _) _ (fade ..), ←mul_assoc (2 * exp 1 * _) _ (fade ..), ←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ N
  have q1 : 16*α^k*W+84*W≤2*exp 1*(100*α^k*W) := by
    have aw:=mul_le_mul_of_nonneg_right ak wn
    have a:=mul_le_mul_of_nonneg_right e1 (mul_nonneg (zero_le_one.trans ak) wn)
    linarith only [aw,wn,a]
  linarith only [q,mul_le_mul_of_nonneg_right q1 (zero_le_one.trans R)]

theorem large_orthant [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (match3 : Matches ν) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : ScalarGap ν c) (J : Fin k ↪ Fin p) (A : Fin k → Vec p)
    (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T H h : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h) (hH : 1 ≤ H) (sh : |t| ≤ H) (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t H α) :
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitPrice k v H (100*α^k*width (fitV k B H) (pop J P) J x) c κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let F := R⁻¹
  let D := fitDual P J A
  let W := 100*α^k*width (fitV k B H) (pop J P) J x
  let C := fitAmp k v H W
  let a := fitDecay c κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos cp kp
  have wn : 0 ≤ W := mul_nonneg (by have := zero_le_one.trans a1;positivity) (width_nn ..)
  have cn : 0 ≤ C := by unfold C fitAmp; positivity
  have en : 0 ≤ C * fitCost k a v T := by
    unfold fitCost fitIntegral fitRate fitAbsorb a
    positivity
  have rs (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp := population_block_inverse_spectrum P data kp up J
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R F fac sp.2.1
  have rep := fit_signed D (raw J x - pop J P) t J x
  have ac : Continuous (fitFactor A) := by unfold fitFactor;fun_prop
  have tc := fit_trial_cont J x t
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : SelfNormalized.GaussianOrthant.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have delta := fit_delta_L1 k ap vp T
  unfold fitOrthant signedOrthant fitPrice
  refine smoothed_orthant_comparison (fitProb ν n) (fitStd p)
    (fun _ => 1) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable
    _ rep.meas rep.base (fitFactor A) ac.measurable hv R F rs sp.2.2.1 sp.2.1
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le) up.le kp
    (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2)
    (fun z => (population_block_spectrum P data J z).2)
    (fun z => (population_block_spectrum P data J z).1)
    q h _ ht en Q qeq (fun θ _ => fit_sign_integrable wgt (by fun_prop) 1)
    (fun θ _ => rep.factor_intg A θ) (fun _ ξ => C*fitDelta a T ξ) ?_ ?_ ?_
  · intro θ he ξ
    simp_rw [fit_contour θ ξ]
    rw [fit_transform, fit_signed_response D A _ (pop_diag data J) fac dual]
    have r := large_relative data wgt bn match3 kp cp gap J x θ (fitFreq ξ) t g tp
      (he.trans eT) ts hH (he.trans eH) sh a1 cap
    rw [fit_delta_eq] at r
    refine r.trans ?_
    unfold C fitAmp Q W a
    rw [mul_assoc (exp (_ * _ / 2))]
    exact fit_compensate v.2 (he.trans eH) (by
      have := width_nn (pop J P) J x (fitV k B H)
      have := zero_le_one.trans a1; unfold fitDelta; positivity)
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn

theorem large_uniform [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t (L*√(logSize n p)) α) :
    let v := fitVariance (m*k*logSize n p)
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        (100*α^k*width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x) *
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
  have e0 := large_orthant data wgt bn match3 kp up cp gap J A fac x t (design_ok x good J hk keep) tp
    (fit_variance_pos Z).ne' q ht hH sh ts eH (eH.trans th) a1 cap
  refine e0.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [show 6*(B+1)*L*(1+k)*√(logSize n p) = fitV k B (L*√D) by unfold fitV D;ring]
    exact fit_price_bound dn zd (mul_nonneg (by have := zero_le_one.trans a1;positivity) (width_nn ..)) kp up cp k1 td
  · unfold gaussianOrthantMass
    exact div_nonneg (integral_nonneg fun _ => exp_nonneg _) (integral_nonneg fun _ => exp_nonneg _)

theorem large_unsmoothed [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t (L*√(logSize n p)) α) :
    let z := m*k*logSize n p
    |fitRawOrthant ν J x t q - signedRawOrthant P A J x t q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        (100*α^k*width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x) *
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
  have s := large_uniform data wgt bn match3 kp up cp gap J A fac x t ap m1 good hk keep ru
    small₁ small₂ q ht hH sh eH a1 cap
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
