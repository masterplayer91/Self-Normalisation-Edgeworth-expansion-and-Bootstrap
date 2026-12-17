import SelfNormalized.Section819OneDamp
import SelfNormalized.Section819CubicSigned
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
theorem fit_orthant [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : ScalarGap ν c) (J : Fin k ↪ Fin p) (A : Fin k → Vec p)
    (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T H h : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h) (hH : 1 ≤ H) (sh : |t| ≤ H) (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16) :
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitPrice k v H (4*width (fitV k B H) (pop J P) J x) c κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let F := R⁻¹
  let D := fitDual P J A
  let W := 4*width (fitV k B H) (pop J P) J x
  let C := fitAmp k v H W
  let a := fitDecay c κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos cp kp
  have wn : 0 ≤ W := mul_nonneg (by norm_num) (width_nn ..)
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
    have r := fit_relative data wgt bn match3 kp cp gap J x θ (fitFreq ξ) t g tp
      (he.trans eT) ts hH (he.trans eH) sh sm
    rw [fit_delta_eq] at r
    refine r.trans ?_
    unfold C fitAmp Q W a
    rw [mul_assoc (exp (_ * _ / 2))]
    exact fit_compensate v.2 (he.trans eH) (by
      have := width_nn (pop J P) J x (fitV k B H)
      unfold fitDelta; positivity)
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn

theorem fit_characteristic (wgt : weightClass ν B) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (j : Fin k) (u : ℝ) :
    charFun ((fitProb ν n).map (fun w => fitTrial J x t w j)) u =
      tangentCF ν (contour 0 (fitAxis j u)) t J x := by
  have h := fit_trial_cont J x t
  have hm : Measurable (fun w => fitTrial J x t w j) :=
    (measurable_pi_apply j).comp h.measurable
  rw [charFun_apply_real, integral_map hm.aemeasurable (by apply Continuous.aestronglyMeasurable; fun_prop),
    ←fit_transform ν J x t (contour 0 (fitAxis j u))]
  apply integral_congr_ae
  filter_upwards with w
  simp [contour,fitAxis,waveArgument,apply_ite Complex.ofReal,mul_ite,ite_mul,Complex.real_smul,one_div]
  ring_nf

theorem fit_damping {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (j : Fin k) (u : ℝ) :
    ‖charFun ((fitProb ν n).map (fun w => fitTrial J x t w j)) u‖ ≤
      exp (-(fitDecay c κ)*min (u^2) (T^2)) := by
  let y := fitAxis j u
  have zero : energy (0 : Vec k) ≤ (T/2)^2 := by simp [energy,sq_nonneg]
  have hh := fourier_envelope data wgt kp cp gap J x 0 y t g tp zero ts
  have a0 : contour (0 : Vec k) 0 = 0 := by ext; simp [contour,waveArgument]
  have mm : mass ν 0 t (pop J P) J x = 1 := by
    simp [mass,a0,realScale,zRow,dRow,linearWave,quadraticWave,mag,mg,tilt,quad]
  have ee : energy y = u^2 := by simp [energy,y,fitAxis,ite_pow]
  rw [mm,one_mul,fade,ee] at hh
  rw [fit_characteristic wgt J x t j u,tangent_eq,norm_mul,correction_unit
    (by intro i;simp [contour,waveArgument]),one_mul]
  exact (wave_norm ..).trans ((le_max_left ..).trans
    (hh.trans_eq (by unfold fitDecay;rw [min_comm];congr 1;ring)))


theorem fit_strip {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T d : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (j : Fin k) (s : ℝ) (dp : 0 < d) :
    (fitProb ν n).real {w | |fitTrial J x t w j - s| ≤ d} ≤ fitStripPrice (fitDecay c κ) T d := by
  have hm : Measurable (fun w => fitTrial J x t w j) :=
    (measurable_pi_apply j).comp (fit_trial_cont J x t).measurable
  letI : IsProbabilityMeasure ((fitProb ν n).map (fun w => fitTrial J x t w j)) :=
    isProbabilityMeasure_map hm.aemeasurable
  have e := SelfNormalized.WildFourier.interval_from_fourier_plateau _
    (fit_decay_pos cp kp) (fit_damping data wgt kp cp gap J x t g tp ts j) s d dp
  rw [map_measureReal_apply hm (by apply measurableSet_le <;> fun_prop)] at e
  exact e

def fitRawOrthant (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p) (x : Rows n p)
    (t : ℝ) (q : Vec k) := (fitProb ν n).real (fitTrial J x t ⁻¹' orthant q)

theorem fit_desmooth {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T d : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (ts : |t| ≤ T/2) (q : Vec k) (dp : 0 < d) {v : ℝ≥0} (hv : v ≠ 0) :
    |fitRawOrthant ν J x t q - fitOrthant ν J x t v q| ≤
      √(k*fitStripPrice (fitDecay c κ) T d) + k*(v/d^2) := by
  have e := noise_removal (fitProb ν n) (fun _ => 1) measurable_const (memLp_const 1)
    (fitTrial J x t) (fit_trial_cont J x t).measurable hv q dp
  rw [setIntegral_const,smul_eq_mul,mul_one] at e
  simp only [one_pow, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Real.sqrt_one, one_mul] at e
  refine e.trans (add_le_add_right (sqrt_le_sqrt ?_) _)
  simpa using sum_le_sum (s:=univ) (fun j _ =>
    fit_strip data wgt kp cp gap J x t g tp ts j (q j) dp)


end OrdinaryWildThreeHalves.EvenFit.One
