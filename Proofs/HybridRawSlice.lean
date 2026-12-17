import RegularNoiseTest
import TranslationAverage
import HybridDisintegration
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand BootstrapInterpolation EmpiricalReservoir
variable {Ω:Type}[MeasurableSpace Ω]

/-- Equality at each nonzero empirical/true reservoir mask, now with actual grouped
native increments, and a genuine probability law of the arbitrary background shift. -/
theorem raw_slice {p:ℕ}{I:Type}[Fintype I]
    (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](P:Measure Ω)[IsProbabilityMeasure P]
    (a t:I→Bool)(S:Set Ω)(onA:∀i,a i=true→μ i=P)(nz:weight μ (majorSet a S) t≠0)
    (Y:I→Ω→EV p)(ym:∀i,Measurable (Y i))(Z:Ω→EV p)(zm:Measurable Z)(h:ℝ)(c:EV p)
    (same:∀i,a i=true→∀v,Y i v=h • Z v+c) (f:Test (EV p)):
    let ν:=(conditional P S).map Z
    let law:=finiteGroup (active t) ν h
    let D:=fun w:inactive t→Ω=>(Fintype.card (active t)) • c+∑i:inactive t,Y i (w i)
    let B:=(background μ a t S).map D
    (fun y:EV p=>∫x:I→Ω,f.value (y+∑i,Y i (x i)) ∂conditioned μ (majorSet a S) t)=
      (fun y=>∫z,∫u,f.value ((y+z)+u) ∂law ∂B):=by
  intro ν law D B
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map zm.aemeasurable
  have dm:Measurable D:=by dsimp [D];fun_prop
  have zhm:Measurable (fun v=>h • Z v):=measurable_const.smul zm
  have se: (conditional P S).map (fun v=>h • Z v)=scaledLaw ν h:=by
    unfold scaledLaw;rw [show ν=(conditional P S).map Z from rfl,Measure.map_map (by fun_prop) zm];rfl
  let L:=(Measure.pi (fun _:active t=>scaledLaw ν h)).map (fun z:active t→EV p=>∑i,z i)
  have idL: L=law:=by
    have x:=finiteGroup_char (active t) (scaledLaw ν h) 1
    have eqn:L=finiteGroup (active t) (scaledLaw ν h) 1:=by simp [L,finiteGroup]
    rw [eqn];apply Measure.ext_of_charFun;funext u
    rw [finiteGroup_char,one_smul,scaledLaw_char,show law=finiteGroup (active t) ν h from rfl,finiteGroup_char]
  obtain ⟨C,cb⟩:=f.bounded
  funext y
  have hs:=hybrid_frozen_sum μ P a t S onA nz Y ym _ zhm c same f.value f.meas (fun z=>by simpa only [Real.norm_eq_abs] using cb z) y
  rw [se] at hs
  apply hs.trans
  change _=∫z,(step law f).value (y+z) ∂(background μ a t S).map D
  have hme:Measurable (fun z=>(step law f).value (y+z)):=(step law f).meas.comp (measurable_const.add measurable_id)
  rw [integral_map dm.aemeasurable hme.aestronglyMeasurable]
  apply integral_congr_ae;filter_upwards with w
  change _=∫u,f.value ((y+D w)+u) ∂law
  rw [←idL]
  have me:Measurable (fun u=>f.value ((y+D w)+u)):=f.meas.comp (measurable_const.add measurable_id)
  change _=∫u,f.value ((y+D w)+u) ∂(Measure.pi (fun _:active t=>scaledLaw ν h)).map (fun z=>∑i,z i)
  rw [integral_map (by fun_prop:Measurable (fun z:active t→EV p=>∑i,z i)).aemeasurable me.aestronglyMeasurable]
  apply integral_congr_ae;filter_upwards with z;apply congrArg f.value;dsimp [D];abel
end SelfNormalized.OrdinaryCLT
