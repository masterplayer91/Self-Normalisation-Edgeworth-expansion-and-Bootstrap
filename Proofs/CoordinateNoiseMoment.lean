import SupCoordinateTests
import CenteredLiftReservoir
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir
private theorem marg_eval {I T:Type*}[Fintype I][MeasurableSpace T](P:Measure T)[IsProbabilityMeasure P](i:I):
    MeasurePreserving (fun x:I→T=>x i) (Measure.pi (fun _:I=>P)) P:=by
  refine ⟨measurable_pi_apply i,?_⟩;ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change (Measure.pi (fun _:I=>P)) ((Function.eval i :(I→T)→T)⁻¹'S)=P S
  rw [←univ_pi_update_univ,Measure.pi_pi]
  have term(j:I):P (Function.update (fun _:I=>univ) i S j)=if j=i then P S else 1:=by by_cases h:j=i <;>simp [h,Function.update]
  simp [term]

theorem coordinate_noise_first (p G:ℕ)(σ:ℝ):
    Integrable (fun z:Vec p=>‖z‖) (coordinateNoise p G σ) ∧
    (∫z:Vec p,‖z‖ ∂coordinateNoise p G σ)≤G*|σ| *(∫u:EV p,‖u‖ ∂compactNoise p):=by
  let L:=scaledLaw (compactNoise p) σ
  let R:=Measure.pi (fun _:Fin G=>L)
  let Y:=fun x:Fin G→EV p=>(coordMap p) (∑i,x i)
  have my:Measurable Y:=(coordMap p).continuous.measurable.comp (by fun_prop)
  have law:R.map Y=coordinateNoise p G σ:=by
    unfold coordinateNoise commonNoise sumGroups;rw [Measure.map_map (coordMap p).continuous.measurable (by fun_prop)];rfl
  have scale:Measurable (fun x:EV p=>σ • x):=measurable_const.smul measurable_id
  have inm:Integrable (fun z:EV p=>‖z‖) (compactNoise p):=by simpa only [pow_one] using compactNoise_moment p 1
  have iL:Integrable (fun z:EV p=>‖z‖) L:=by
    apply (integrable_map_measure measurable_id.norm.aestronglyMeasurable scale.aemeasurable).2
    simpa only [Function.comp_def,id_eq,norm_smul,Real.norm_eq_abs] using inm.const_mul |σ|
  have eL:(∫z:EV p,‖z‖ ∂L)=|σ| *(∫z:EV p,‖z‖ ∂compactNoise p):=by
    unfold L scaledLaw;rw [integral_map scale.aemeasurable (show Measurable (fun z:EV p=>‖z‖) by fun_prop).aestronglyMeasurable];simp only [norm_smul,Real.norm_eq_abs,integral_const_mul]
  have each(i:Fin G):Integrable (fun x:Fin G→EV p=>‖x i‖) R:=
    ((marg_eval L i).integrable_comp measurable_id.norm.aestronglyMeasurable).2 iL
  have eval(i:Fin G):(∫x:Fin G→EV p,‖x i‖ ∂R)=∫z:EV p,‖z‖ ∂L:=by
    have a:=integral_map (μ:=Measure.pi (fun _:Fin G=>L)) (marg_eval L i).measurable.aemeasurable measurable_id.norm.aestronglyMeasurable;rw [(marg_eval L i).map_eq] at a;exact a.symm
  have b(x:Fin G→EV p):‖Y x‖≤∑i,‖x i‖:=(sup_bounds (∑i,x i)).1.trans (norm_sum_le _ _)
  have maj:=integrable_finset_sum (univ:Finset (Fin G)) (fun i _=>each i)
  have fint:Integrable (fun x=>‖Y x‖) R:=maj.mono' my.norm.aestronglyMeasurable (ae_of_all _ fun x=>by simpa using b x)
  rw [←law]
  refine ⟨(integrable_map_measure measurable_id.norm.aestronglyMeasurable my.aemeasurable).2 fint,?_⟩
  rw [integral_map my.aemeasurable (show Measurable (fun z:Vec p=>‖z‖) by fun_prop).aestronglyMeasurable]
  apply (integral_mono fint maj b).trans_eq
  rw [integral_finset_sum _ (fun i _=>each i)];simp [eval,eL];ring
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.coordinate_noise_first
