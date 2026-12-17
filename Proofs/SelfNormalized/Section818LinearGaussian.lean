import SelfNormalized.Section818LargeResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

theorem ordinary_Gaussian {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (J:Finset (Fin p)) (s:ℝ):
    (fitStd p).real (fitFactor (fun i=>A (coreIndex J i)) ⁻¹' orthant (flatCut s))=
      upperIntersection A J s:=by
  let e:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let μ:=standardArray p
  let X:=correlatedObservation A
  have xm(j:Fin p):Measurable (fun z=>X z j):=by dsimp only [X,correlatedObservation];fun_prop
  have m(j:Fin p):μ.map (fun z=>X z j)=gaussianReal 0 1:=by
    have d(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans ((gaussian_class_from_data P data).1 i).2
    have q:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A d j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) (measurable_factor A)] at q
    exact q
  have atom(j:Fin p):∀ᵐ z ∂μ,X z j≠s:=by
    have zp:=Measure.map_apply (μ:=μ) (xm j) (measurableSet_singleton s)
    have null:(gaussianReal 0 1) {s}=0:=gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton s)
    rw [m j,null] at zp
    apply ae_iff.mpr
    simpa only [not_not,Set.preimage,Set.mem_singleton_iff] using zp.symm
  have cont:∀ᵐ z ∂μ,∀ j,X z j≠s:=ae_all_iff.mpr atom
  symm
  apply measureReal_congr
  filter_upwards [cont] with z hz
  apply propext
  change (∀j∈J,s<X z j) ↔ (∀l:Fin J.card,s≤X z (e l))
  constructor
  · exact fun h l=>(h _ (J.orderEmbOfFin_mem rfl l)).le
  · intro h j hj
    have mj:j∈Set.range (J.orderEmbOfFin rfl):=by rwa [J.range_orderEmbOfFin rfl]
    obtain ⟨l,rfl⟩:=mj
    exact lt_of_le_of_ne (h l) (hz _).symm

def gaussMask (A:Matrix (Fin p) (Fin p) ℝ) (S:Finset (Fin p)) (t:ℝ):=
  atoms (fitStd p) (maskPattern S (modulus (correlatedObservation A)) t)

theorem mask_gauss (A:Matrix (Fin p) (Fin p) ℝ) (S:Finset (Fin p)) {t:ℝ}
    (ht:0≤t) (J:Finset (Fin p)):
    intersection (gaussMask A S t) J=if J⊆S then weight A t 1 J else 0:=by
  let X:=correlatedObservation A
  have m (j):Measurable (fun z=>X z j):=by unfold X correlatedObservation;fun_prop
  have ma (j):Measurable (fun z=>modulus X z j):=(m j).abs
  unfold gaussMask
  rw [mask_atoms _ _ _ ma,maskMass,all_signs _ X m J ht]
  have id(o:Orient p): reflect o ∘ X=correlatedObservation (factor o A):=funext fun g=>(obs_eq o A g).symm
  simp only [id,weight,upperIntersection,mul_one];rfl

end OrdinaryWildThreeHalves.EvenFit
end
