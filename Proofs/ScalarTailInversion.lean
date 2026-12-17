import ScalarGaussianTail
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators NNReal
namespace SelfNormalized.ScalarTangent
open ShiftedInversion
set_option maxHeartbeats 900000

def upper (weak:Bool) (x:ℝ):Set (V 1):=if weak then {y | x≤y 0} else {y | x<y 0}
theorem upper_meas (weak:Bool) (x:ℝ):MeasurableSet (upper weak x):=by
  cases weak with
  | false=>exact measurableSet_lt measurable_const (measurable_pi_apply (0:Fin 1))
  | true=>exact measurableSet_le measurable_const (measurable_pi_apply (0:Fin 1))
theorem upper_forget (weak:Bool) (x:ℝ): upper weak x =ᵐ[(volume:Measure (V 1))] upper false x :=by
  cases weak with
  | false=>rfl
  | true=>
    let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
    have h:∀ᵐt:ℝ,t≠x:=compl_mem_ae_iff.mpr (measure_singleton x)
    have hh:∀ᵐv:V 1,e v≠x:=(volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving.ae h
    filter_upwards [hh] with v hv
    apply propext
    change (x≤v 0)↔ x<v 0
    exact ⟨fun h=>lt_of_le_of_ne h (Ne.symm hv),le_of_lt⟩

theorem upper_exp (weak:Bool) {a:ℝ} (ap:0<a) (x:ℝ):
    IntegrableOn (fun y:V 1=>Real.exp (-a*y 0)) (upper weak x) ∧
    (∫y in upper weak x,Real.exp (-a*y 0))=Real.exp (-a*x)/a :=by
  let e:V 1 ≃ᵐ ℝ:=MeasurableEquiv.funUnique (Fin 1) ℝ
  let f:=fun v:ℝ=>Real.exp (-a*v)
  have mp:MeasurePreserving e (volume:Measure (V 1)) (volume:Measure ℝ):=volume_preserving_funUnique (Fin 1) ℝ
  have emb:MeasurableEmbedding e:=e.measurableEmbedding
  have hh:=upper_forget weak x
  have h:(upper false x)=(e ⁻¹' Ioi x):=rfl
  have re:volume.restrict (upper weak x)=volume.restrict (upper false x):=Measure.restrict_congr_set hh
  constructor
  · unfold IntegrableOn
    rw [re,h]
    have v:IntegrableOn f (Ioi x):=integrableOn_exp_mul_Ioi (a:= -a) (neg_neg_of_pos ap) x
    exact (mp.integrableOn_comp_preimage emb (f:=f) (s:=Ioi x)).mpr v
  · rw [re,h]
    have est:=mp.setIntegral_preimage_emb emb f (Ioi x)
    apply est.trans
    have ev:=integral_exp_mul_Ioi (a:= -a) (neg_neg_of_pos ap) x
    change (∫y in Ioi x,exp (-a*y))=_
    rw [ev];ring

theorem upper_density_cost (weak:Bool) {a B:ℝ} (ap:0<a) (B0:0≤B) (x:ℝ) (f g:V 1→ℝ)
    (fm:Integrable f) (gm:Integrable g) (bound:∀y,|f y-g y|≤B*Real.exp (-a*y 0)):
    |(∫y in upper weak x,f y)-(∫y in upper weak x,g y)|≤B*Real.exp (-a*x)/a:=by
  obtain ⟨ix,ev⟩:=upper_exp weak ap x
  rw [←integral_sub fm.integrableOn gm.integrableOn,←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (ix.const_mul B) (ae_of_all _ bound)).trans_eq
  rw [integral_const_mul,ev];ring

theorem smoothed_scalar_inversion {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure Λ) [IsProbabilityMeasure ν]
    (w:Ω→ℝ) (v:Λ→ℝ) (X:Ω→ℝ) (Y:Λ→ℝ) (wm:Measurable w) (vm:Measurable v)
    (wi:Integrable w μ) (vi:Integrable v ν) (xm:Measurable X) (ym:Measurable Y)
    (a σ x H:ℝ) (ap:0<a) (sp:0<σ) (H0:0≤H) (weak:Bool)
    (tx:Integrable (fun t=>w t*Real.exp (a*X t)) μ) (ty:Integrable (fun t=>v t*Real.exp (a*Y t)) ν) :
    let F:=fun (t:Ω) (_:Fin 1)=>X t
    let G:=fun (t:Λ) (_:Fin 1)=>Y t
    let α:V 1:=fun _=>a
    let L:=fun z:V 1=>transform μ w F α (σ⁻¹ • z)-transform ν v G α (σ⁻¹ • z)
    (sqrt (2*π)*σ)⁻¹*(∫ z,‖L z‖ ∂freq 1)≤H →
    |(∫ y,w y*(freq 1).real {z | F y+σ • z∈upper weak x} ∂μ)-
     (∫ y,v y*(freq 1).real {z | G y+σ • z∈upper weak x} ∂ν)| ≤
       H*Real.exp (σ^2*a^2/2-a*x)/a :=by
  intro F G α L lim
  have fm:Measurable F:=measurable_pi_lambda _ fun _=>xm
  have gm:Measurable G:=measurable_pi_lambda _ fun _=>ym
  have uh:=upper_meas weak x
  rw [smoothed_event_bandwidth sp μ w F wm wi fm _ uh,smoothed_event_bandwidth sp ν v G vm vi gm _ uh]
  have de (y:V 1):|density σ μ w F y-density σ ν v G y|≤
    (H*Real.exp (σ^2*a^2/2))*Real.exp (-a*y 0):=by
    have h:=bandwidth_comparison sp μ ν w v F G α y wm vm fm gm
      (by simpa only [dot,α,F,Fin.sum_univ_one] using tx) (by simpa only [dot,α,G,Fin.sum_univ_one] using ty)
    rw [pow_one,show dot α y=a*y 0 by simp [dot,α],show dot α α=a^2 by simp [dot,α,sq]] at h
    have o:=mul_le_mul_of_nonneg_right lim (Real.exp_pos (σ^2*a^2/2-a*y 0)).le
    apply h.trans
    calc _=((sqrt (2*π)*σ)⁻¹*(∫z,‖L z‖ ∂freq 1))*Real.exp (σ^2*a^2/2-a*y 0):=by dsimp [L];rw [show -(a*y 0)+σ^2*a^2/2=σ^2*a^2/2-a*y 0 by ring];ring
         _≤_:=o
         _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring
  have cmp:=upper_density_cost weak ap (mul_nonneg H0 (Real.exp_pos _).le) x _ _
    (smoothed_event_integrable sp μ w F wm wi fm) (smoothed_event_integrable sp ν v G vm vi gm) de
  apply cmp.trans_eq
  rw [mul_assoc,←Real.exp_add];congr 2;ring
end SelfNormalized.ScalarTangent
