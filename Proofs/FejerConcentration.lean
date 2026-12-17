import ThirdMomentWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalThird
open FittedWidth (uniformRank)
variable {Ω:Type*} [MeasurableSpace Ω]

private theorem int_cos {E:Type*}[MeasurableSpace E](μ:Measure E)[IsFiniteMeasure μ]
    (f:E→ℝ)(mf:Measurable f):Integrable (fun z=>Real.cos (f z)) μ:=
  (integrable_const (μ:=μ) (1:ℝ)).mono' mf.cos.aestronglyMeasurable (ae_of_all _ fun _=>Real.abs_cos_le_one _)

/-- Fejér's nonnegative kernel as a double uniform-frequency average.
This is a probability identity for a finite window. -/
theorem pair_cos (w:ℝ) :
    (∫z:ℝ×ℝ,Real.cos (w*(z.1-z.2)) ∂uniformRank.prod uniformRank)=
      ‖Cramer.phi uniformRank (fun u=>w*u)‖^2 := by
  have e:=Cramer.deficit_identity uniformRank (fun u=>w*u) (by fun_prop)
  simp_rw [←mul_sub] at e
  have ii:=int_cos (uniformRank.prod uniformRank) (fun z:ℝ×ℝ=>w*(z.1-z.2)) (by fun_prop)
  rw [integral_sub (integrable_const _) ii,integral_const,measureReal_univ_eq_one,one_smul] at e
  linarith

private theorem freq_interval : ∀ᵐ u ∂uniformRank, u∈Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc
private theorem interval_pair : ∀ᵐ z ∂uniformRank.prod uniformRank, |z.1-z.2|≤1 := by
  have f:MeasurePreserving Prod.fst (uniformRank.prod uniformRank) uniformRank:=⟨measurable_fst,by simp⟩
  have g:MeasurePreserving Prod.snd (uniformRank.prod uniformRank) uniformRank:=⟨measurable_snd,by simp⟩
  filter_upwards [f.quasiMeasurePreserving.ae freq_interval,g.quasiMeasurePreserving.ae freq_interval] with z h k
  exact abs_le.mpr ⟨by linarith [h.1,k.2],by linarith [h.2,k.1]⟩

private theorem pair_lower {u:ℝ}(hu:|u|≤1/2):
    1/2≤∫z:ℝ×ℝ,Real.cos (u*(z.1-z.2)) ∂uniformRank.prod uniformRank := by
  have h:∀ᵐ z ∂uniformRank.prod uniformRank,1/2≤Real.cos (u*(z.1-z.2)):=by
    filter_upwards [interval_pair] with z hz
    have b:|u*(z.1-z.2)|≤Real.pi/3:=by
      rw [abs_mul]
      apply (mul_le_mul hu hz (abs_nonneg _) (by norm_num)).trans
      linarith [Real.two_le_pi]
    have v:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) b
    simpa [Real.cos_pi_div_three,Real.cos_abs] using v
  simpa using integral_mono_ae (integrable_const _) (int_cos _ _ (by fun_prop)) h

private theorem real_wave_shift (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→ℝ)(my:Measurable Y)(u x:ℝ):
    (∫z,Real.cos (u*(Y z-x)) ∂μ)≤‖wave μ Y u‖ := by
  let f (z:Ω):=Complex.exp (((u*(Y z-x):ℝ):ℂ)*Complex.I)
  have mf:Measurable f:=by dsimp [f];fun_prop
  have it:Integrable f μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' mf.aestronglyMeasurable
    (ae_of_all _ fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  have e := integral_re it
  change (∫z,(f z).re ∂μ)=(∫z,f z ∂μ).re at e
  have q(z:Ω):(f z).re=Real.cos (u*(Y z-x)):=Complex.exp_ofReal_mul_I_re _
  simp_rw [q] at e
  rw [e];apply (Complex.re_le_norm _).trans
  have fct(z:Ω):f z=Complex.exp (((-(u*x):ℝ):ℂ)*Complex.I)*Complex.exp (((u*Y z:ℝ):ℂ)*Complex.I):=by
    unfold f;rw [←Complex.exp_add];push_cast;congr 1;ring
  simp_rw [fct];rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul];exact le_rfl

private theorem gauss_double {c T:ℝ}(cp:0<c)(tp:0<T):
    (∫z:ℝ×ℝ,Real.exp (-c*(T*(z.1-z.2))^2) ∂uniformRank.prod uniformRank) ≤ Real.sqrt (Real.pi/c)/T := by
  let b:=c*T^2
  have bp:0<b:=by dsimp [b];positivity
  let g:=fun u:ℝ=>Real.exp (-b*u^2)
  have gi:Integrable g:=integrable_exp_neg_mul_sq bp
  have same(z:ℝ×ℝ):Real.exp (-c*(T*(z.1-z.2))^2)=g (z.2-z.1):=by
    dsimp [g,b];congr 1;ring
  simp_rw [same]
  have ii:Integrable (fun z:ℝ×ℝ=>g (z.2-z.1)) (uniformRank.prod uniformRank):=by
    apply (integrable_const (μ:=uniformRank.prod uniformRank) (1:ℝ)).mono' (show Measurable (fun z:ℝ×ℝ=>g (z.2-z.1)) by dsimp [g];fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun z=>by dsimp [g];rw [abs_of_pos (exp_pos _)];apply Real.exp_le_one_iff.2;exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) (sq_nonneg _)
  rw [integral_prod _ ii]
  have bd (x:ℝ):(∫t,g (t-x) ∂uniformRank)≤ Real.sqrt (Real.pi/b):=by
    have ig:Integrable (fun t=>g (t-x)):=by simpa only [sub_eq_add_neg] using gi.comp_add_right (-x)
    have w:=setIntegral_le_integral (s:=Ioc (0:ℝ) 1) ig (ae_of_all _ fun t=>(Real.exp_pos _).le)
    rw [integral_sub_right_eq_self (μ:=volume) g x] at w
    exact w.trans_eq (integral_gaussian b)
  have out:=integral_mono_ae ii.integral_prod_left (integrable_const (μ:=uniformRank) (Real.sqrt (Real.pi/b))) (ae_of_all _ bd)
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at out
  apply out.trans_eq
  rw [show Real.pi/b=(Real.pi/c)/T^2 by dsimp [b];ring,Real.sqrt_div (by positivity),Real.sqrt_sq tp.le]

/-- A scalar interval bound uses damping only to frequency T. The underlying
distribution may be purely atomic, and the interval may have zero width. -/
theorem fejer_strip (μ:Measure Ω)[IsProbabilityMeasure μ](Y:Ω→ℝ)(my:Measurable Y)
    (x:ℝ){w c T:ℝ}(cp:0<c)(tp:0<T)(tw:T*w≤1/2)
    (band:∀t:ℝ,|t|≤T→‖wave μ Y t‖≤Real.exp (-c*t^2)) :
    μ.real {z | abs (Y z-x) ≤ w} ≤ 2*Real.sqrt (Real.pi/c)/T := by
  let F (z:Ω)(uv:ℝ×ℝ):=Real.cos ((T*(Y z-x))*(uv.1-uv.2))
  let ν:=uniformRank.prod uniformRank
  let A:Set Ω:={z| |Y z-x|≤w}
  have ma:MeasurableSet A:=measurableSet_le (my.sub_const x).abs measurable_const
  have ii:Integrable (Function.uncurry F) (μ.prod ν):=int_cos _ _ (by change Measurable (fun z:Ω×(ℝ×ℝ)=>(T*(Y z.1-x))*(z.2.1-z.2.2));fun_prop)
  have pw(z:Ω):A.indicator (fun _=>(1/2:ℝ)) z≤∫uv,F z uv ∂ν:=by
    by_cases hz:z∈A
    · rw [indicator_of_mem hz]
      apply pair_lower
      rw [abs_mul,abs_of_pos tp];exact (mul_le_mul_of_nonneg_left hz tp.le).trans tw
    · rw [indicator_of_not_mem hz];change 0≤∫uv:ℝ×ℝ,Real.cos (_*(uv.1-uv.2)) ∂uniformRank.prod uniformRank
      rw [pair_cos];exact sq_nonneg _
  have lo:=integral_mono ((integrable_const (μ:=μ) _).indicator ma) ii.integral_prod_left pw
  rw [integral_indicator ma,setIntegral_const,smul_eq_mul] at lo
  simp only [Function.uncurry_apply_pair] at lo
  rw [integral_integral_swap ii] at lo
  have it:Integrable (fun uv:ℝ×ℝ=>Real.exp (-c*(T*(uv.1-uv.2))^2)) ν:=by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' (show Measurable (fun uv:ℝ×ℝ=>Real.exp (-c*(T*(uv.1-uv.2))^2)) by fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun uv=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (sq_nonneg _)
  have hi:=integral_mono_ae ii.integral_prod_right it (show ∀ᵐ uv ∂ν, (∫z,F z uv ∂μ)≤Real.exp (-c*(T*(uv.1-uv.2))^2) by
    filter_upwards [interval_pair] with uv huv
    have eq (z:Ω):F z uv=Real.cos ((T*(uv.1-uv.2))*(Y z-x)):=by dsimp [F];congr 1;ring
    simp_rw [eq]
    exact (real_wave_shift μ Y my _ x).trans (band _ (by rw [abs_mul,abs_of_pos tp];exact (mul_le_mul_of_nonneg_left huv tp.le).trans_eq (mul_one T))))
  have top:=gauss_double cp tp
  change μ.real A≤_
  have combine : μ.real A * (1/2) ≤ Real.sqrt (Real.pi/c)/T := lo.trans (hi.trans top)
  rw [mul_div_assoc]
  linarith only [combine]
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.fejer_strip
