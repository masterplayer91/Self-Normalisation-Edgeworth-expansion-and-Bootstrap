import CompactPhysicalDensity
import ReservoirPartition
import RowExperiment
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal FourierTransform
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand BootstrapInterpolation

def scaledLaw {p:ℕ}(μ:Measure (EV p))(h:ℝ):Measure (EV p):=μ.map (fun x=>h • x)
instance {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ](h:ℝ):IsProbabilityMeasure (scaledLaw μ h):=
    isProbabilityMeasure_map (by fun_prop:Measurable (fun x:EV p=>h • x)).aemeasurable

theorem scaledLaw_char {p:ℕ}(μ:Measure (EV p))[IsProbabilityMeasure μ](h:ℝ)(t:EV p):
    charFun (scaledLaw μ h) t=charFun μ (h • t):=by
  simp only [scaledLaw,charFun_map_smul]

def commonNoise (p G:ℕ)(σ:ℝ):Measure (EV p):=sumGroups (fun _:Fin G=>scaledLaw (compactNoise p) σ)
instance (p G:ℕ)(σ:ℝ):IsProbabilityMeasure (commonNoise p G σ):=sumGroupsProb _

/-- Every allocation uses exactly the same G noise vectors, independently of the
number of retained rows, their generator, and the stage of the replacement. -/
theorem common_noise_law {p G:ℕ}(laws:Fin G→Measure (EV p))[∀i,IsProbabilityMeasure (laws i)](σ:ℝ):
    sumGroups (fun i=>addNoise (laws i) (compactNoise p) σ)=addNoise (sumGroups laws) (commonNoise p G σ) 1:=by
  apply Measure.ext_of_charFun;funext t
  rw [sumGroups_char,addNoise_transform,sumGroups_char,one_smul]
  simp_rw [addNoise_transform,prod_mul_distrib]
  congr 1
  change _=charFun (sumGroups (fun _:Fin G=>scaledLaw (compactNoise p) σ)) t
  rw [sumGroups_char];simp only [scaledLaw_char]

theorem shift_common_step {p:ℕ}(P Q:Measure (EV p))[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (f:Test (EV p)):
    step P (step Q f)=step (addNoise P Q 1) f:=by
  ext x
  let F:=fun q:EV p×EV p=>f.value (x+(q.1+q.2))
  have mF:Measurable F:=f.meas.comp (measurable_const.add (measurable_fst.add measurable_snd))
  have ifs:Integrable F (P.prod Q):=f.integrable_comp _ (measurable_const.add (measurable_fst.add measurable_snd))
  have e:∫q,F q ∂P.prod Q=(∫y,∫z,f.value (x+y+z) ∂Q ∂P):=by rw [integral_prod _ ifs];simp [F,add_assoc]
  change (∫y,∫z,f.value (x+y+z) ∂Q ∂P)=∫z,f.value (x+z) ∂(P.prod Q).map (fun y:EV p×EV p=>y.1+(1:ℝ) • y.2)
  simp only [one_smul]
  let v:=fun z:EV p=>f.value (x+z)
  have vm:Measurable v:=f.meas.comp (measurable_const.add measurable_id)
  change _=∫z,v z ∂(P.prod Q).map (fun p:EV p×EV p=>p.1+p.2)
  rw [integral_map (measurable_fst.add measurable_snd).aemeasurable vm.aestronglyMeasurable,←e]

theorem step_indicator_probability {E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E]
    [SecondCountableTopology E](P:Measure E)[IsProbabilityMeasure P](A:Set E)(am:MeasurableSet A)(x:E):
    (step P (indicatorTest A am)).value x=P.real {z|x+z∈A}:=by
  let U:={z:E|x+z∈A}
  have um:MeasurableSet U:=(measurable_const.add measurable_id) am
  have eqn:(fun z:E=>(indicatorTest A am).value (x+z))=U.indicator (fun _=>1):=by
    funext z;by_cases hz:x+z∈A <;> simp [indicatorTest,U,hz]
  change (∫z,(indicatorTest A am).value (x+z) ∂P)=_;rw [eqn,integral_indicator um];simp [U]
end SelfNormalized.OrdinaryCLT
