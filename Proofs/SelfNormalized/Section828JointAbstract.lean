import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 500000

variable {X Z:Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {Q:Measure X} {μ:Measure Z}
  {g h:Z→ℂ} {J R:Z→X→ℂ} {A:X→ℝ} {B:Z→ℝ}

theorem joint_dominated (gm:Measurable g) (hm:Measurable h)
    (jm:Measurable (fun v:X×Z=>J v.2 v.1)) (rm:Measurable (fun v:X×Z=>R v.2 v.1))
    (ai:Integrable A Q) (gi:Integrable (fun z=>‖g z‖*B z) μ) (hi:Integrable h μ)
    (jb:∀z x,‖J z x‖≤A x*B z) (rb:∀z x,‖R z x‖≤2):
    Integrable (Function.uncurry (fun x (y:Z×Z)=>g y.1*h y.2*(J y.1 x*R y.2 x))) (Q.prod (μ.prod μ)):=by
  have w:Measurable (fun v:X×Z×Z=>g v.2.1*h v.2.2):=
    (gm.comp (measurable_fst.comp measurable_snd)).mul (hm.comp (measurable_snd.comp measurable_snd))
  have t:Measurable (fun v:X×Z×Z=>J v.2.1 v.1*R v.2.2 v.1):=
    (jm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (rm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ((ai.const_mul 2).mul_prod (gi.mul_prod hi.norm)).mono' (w.mul t).aestronglyMeasurable ?_
  filter_upwards with v
  simp only [Function.uncurry,norm_mul]
  have l:=jb v.2.1 v.1
  have e:=rb v.2.2 v.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul l e (norm_nonneg _) ((norm_nonneg _).trans l))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

/-- Separate the two frequency integrals at fixed sample, then average.
The decomposition is legitimate for a shared sample with correlated integrands. -/
theorem joint_abstract [SigmaFinite μ] [SigmaFinite Q]
    (i:Integrable (Function.uncurry (fun x (y:Z×Z)=>
      g y.1*h y.2*(J y.1 x*R y.2 x))) (Q.prod (μ.prod μ))):
    Integrable (fun x=>(∫z,g z*J z x ∂μ)*(∫u,h u*R u x ∂μ)) Q ∧
    Integrable (fun y:Z×Z=>g y.1*h y.2*(∫x,J y.1 x*R y.2 x ∂Q)) (μ.prod μ) ∧
    (∫x,(∫z,g z*J z x ∂μ)*(∫u,h u*R u x ∂μ) ∂Q)=
      ∫y:Z×Z,g y.1*h y.2*(∫x,J y.1 x*R y.2 x ∂Q) ∂μ.prod μ:=by
  let F:=fun x (y:Z×Z)=>g y.1*h y.2*(J y.1 x*R y.2 x)
  have l (x:X):(∫y,F x y ∂μ.prod μ)=(∫z,g z*J z x ∂μ)*(∫u,h u*R u x ∂μ):=by
    rw [←integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold F
    ring
  have r (y:Z×Z):
      (∫x,F x y ∂Q)=g y.1*h y.2*(∫x,J y.1 x*R y.2 x ∂Q):=integral_const_mul ..
  refine ⟨i.integral_prod_left.congr (Filter.Eventually.of_forall l),
    i.integral_prod_right.congr (Filter.Eventually.of_forall r),?_⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall l)).symm.trans
    ((integral_integral_swap i).trans (integral_congr_ae (Filter.Eventually.of_forall r)))

#print axioms joint_abstract
end SelfNormalized.TwoRunBounds.Pop
end
