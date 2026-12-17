import NoGapReservoir
import BoundedCovarianceBand
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalOrdinary
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}
def corrMean (μ:Measure Ω)(g:Ω→EV p):EV p:=∫x,g x ∂μ
def perturbed (μ:Measure Ω)(Y g:Ω→EV p)(w:Ω):EV p:=Y w+(g w-corrMean μ g)
theorem inner_mean (μ:Measure Ω)(g:Ω→EV p)(gi:Integrable g μ)(u:EV p):
    (∫x,⟪g x,u⟫ ∂μ)=⟪corrMean μ g,u⟫:=by
  convert (innerSL ℝ u).integral_comp_comm gi using 1 <;> first | exact integral_congr_ae (ae_of_all _ (fun x=>real_inner_comm _ _)) | exact real_inner_comm _ _

/-- Uniform stability of a nondegenerate centered score after an arbitrary
bounded fitted perturbation, with centering performed under the very same
conditional row law. -/
theorem perturb_core (μ:Measure Ω)[IsProbabilityMeasure μ](Y g:Ω→EV p)(ym:Measurable Y)(gm:Measurable g)
    {K D κ:ℝ}(Yb:∀ᵐx ∂μ,‖Y x‖≤K)(gb:∀ᵐx ∂μ,‖g x‖≤D)
    (cent:∀u:EV p,∫x,⟪Y x,u⟫ ∂μ=0)
    (lower:∀u:EV p,κ/2*‖u‖^2≤∫x,⟪Y x,u⟫^2 ∂μ)(drift:32*D^2≤κ):
    let ν:=μ.map (perturbed μ Y g)
    (∀ᵐx ∂ν,‖x‖≤K+2*D) ∧
    (∀u:EV p,∫x,⟪x,u⟫ ∂ν=0) ∧ (∀u:EV p,κ/8*‖u‖^2≤∫x,⟪x,u⟫^2 ∂ν):=by
  intro ν
  have K0:0≤K:=by obtain ⟨x,h⟩:=Yb.exists;exact (norm_nonneg _).trans h
  have D0:0≤D:=by obtain ⟨x,h⟩:=gb.exists;exact (norm_nonneg _).trans h
  have ig:Integrable g μ:=(integrable_const (μ:=μ) D).mono' gm.aestronglyMeasurable gb
  have mb:‖corrMean μ g‖≤D:=by simpa [corrMean] using norm_integral_le_of_norm_le_const gb
  have mf:Measurable (perturbed μ Y g):=ym.add (gm.sub measurable_const)
  have B:∀ᵐx ∂μ,‖perturbed μ Y g x‖≤K+2*D:=by
    filter_upwards [Yb,gb] with x yb xb
    apply (norm_add_le ..).trans
    linarith [norm_sub_le (g x) (corrMean μ g)]
  refine ⟨(ae_map_iff mf.aemeasurable (measurableSet_le measurable_id.norm measurable_const)).mpr B,?_,?_⟩
  · intro u
    rw [show ν=μ.map (perturbed μ Y g) from rfl,integral_map mf.aemeasurable (show Continuous (fun z:EV p=>⟪z,u⟫) by fun_prop).measurable.aestronglyMeasurable]
    have it (f:Ω→EV p)(m:Measurable f){C:ℝ}(b:∀ᵐx ∂μ,‖f x‖≤C):Integrable (fun x=>⟪f x,u⟫) μ:=by
      apply (integrable_const (μ:=μ) (C*‖u‖)).mono' ((show Continuous (fun z:EV p=>⟪z,u⟫) by fun_prop).measurable.comp m).aestronglyMeasurable
      filter_upwards [b] with x hx
      exact (abs_real_inner_le_norm (f x) u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    simp only [perturbed,inner_add_left,inner_sub_left]
    rw [integral_add (f:=fun x=>⟪Y x,u⟫) (g:=fun x=>⟪g x,u⟫-⟪corrMean μ g,u⟫) (it Y ym Yb) ((it g gm gb).sub (integrable_const _)),integral_sub (f:=fun x=>⟪g x,u⟫) (g:=fun _=>⟪corrMean μ g,u⟫) (it g gm gb) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul,inner_mean μ g ig u,cent,sub_self,add_zero]
  · intro u
    rw [show ν=μ.map (perturbed μ Y g) from rfl,integral_map mf.aemeasurable (show Continuous (fun z:EV p=>(⟪z,u⟫)^2) by fun_prop).measurable.aestronglyMeasurable]
    have sqI(f:Ω→EV p)(m:Measurable f){C:ℝ}(cp:0≤C)(b:∀ᵐx ∂μ,‖f x‖≤C):Integrable (fun x=>⟪f x,u⟫^2) μ:=by
      apply (integrable_const (μ:=μ) ((C*‖u‖)^2)).mono' ((show Continuous (fun z:EV p=>(⟪z,u⟫)^2) by fun_prop).measurable.comp m).aestronglyMeasurable
      filter_upwards [b] with x hx
      change ‖⟪f x,u⟫^2‖≤(C*‖u‖)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (⟪f x,u⟫)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (f x) u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) 2
    have gbound:∀ᵐ x ∂μ,(⟪Y x,u⟫)^2/2-(2*D*‖u‖)^2≤(⟪perturbed μ Y g x,u⟫)^2:=by
      filter_upwards [gb] with x xb
      have ab:=abs_real_inner_le_norm (g x-corrMean μ g) u
      have num:‖g x-corrMean μ g‖≤2*D:=(norm_sub_le ..).trans (by linarith)
      have sq:=pow_le_pow_left₀ (abs_nonneg _) (ab.trans (mul_le_mul_of_nonneg_right num (norm_nonneg _))) 2;rw [sq_abs] at sq
      simp only [perturbed,inner_add_left]
      nlinarith only [sq,sq_nonneg (⟪Y x,u⟫+2*⟪g x-corrMean μ g,u⟫)]
    have iv:=integral_mono_ae (((sqI Y ym K0 Yb).div_const 2).sub (integrable_const _)) (sqI _ mf (by linarith) B) gbound
    change (∫x,(⟪Y x,u⟫)^2/2-(2*D*‖u‖)^2 ∂μ)≤_ at iv
    rw [integral_sub ((sqI Y ym K0 Yb).div_const 2) (integrable_const _),integral_div,integral_const,measureReal_univ_eq_one,one_smul] at iv
    nlinarith only [lower u,iv,mul_le_mul_of_nonneg_right drift (sq_nonneg ‖u‖)]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.perturb_core
