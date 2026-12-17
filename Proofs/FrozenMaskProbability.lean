import HeldOutEmpirical
import ReservoirSplit
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped Classical NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands

/-- Exact raw set probability on the observed common-index mask. Each frozen
label configuration may determine a different measurable acceptance region. -/
theorem frozen_mask_probability {p k d N M:ℕ}[NeZero N](F:Frame p k d)(K:ℝ)
    (z:Rows N p)(m₀:V p)(a:Fin M→Bool)(h:ℝ)(U:(inactive a→Fin N)→Set (EV k))(um:∀w,MeasurableSet (U w)):
    let μ:=keptRows K z m₀
    let V:=centeredLiftLaw F μ
    let Rest:=Measure.pi fun _:inactive a=>restLaw K z
    let H:=conditioned (fun _:Fin M=>indexLaw N) (fun _=>keptIndices K z) a
    H.real {b | h • ∑i:active a,centeredLift F μ (z (b i)+m₀)∈U (fun i:inactive a=>b i)}=
     ∫w,(finiteGroup (active a) V h).real (U w) ∂Rest:=by
  intro μ V Rest H
  let P:=Measure.pi (fun _:active a=>V)
  letI:IsProbabilityMeasure V:=inferInstanceAs (IsProbabilityMeasure (centeredLiftLaw F (keptRows K z m₀)))
  letI:IsProbabilityMeasure P:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure Rest:=Measure.pi.instIsProbabilityMeasure _
  let X:=fun x:active a→EV k=>h • ∑i,x i
  have xm:Measurable X:=by dsimp [X];fun_prop
  let B:={q:(active a→EV k)×(inactive a→Fin N)|X q.1∈U q.2}
  have bm:MeasurableSet B:=by
    have eqn:B=⋃w:(inactive a→Fin N),(X ⁻¹' U w) ×ˢ ({w}:Set (inactive a→Fin N)):=by
      ext q;simp only [B,mem_setOf_eq,mem_iUnion,mem_prod,Set.mem_preimage,Set.mem_singleton_iff]
      constructor;intro h;exact ⟨q.2,h,rfl⟩
      rintro ⟨w,hh,e⟩;simpa only [e] using hh
    rw [eqn];exact MeasurableSet.iUnion (fun w=>(xm (um w)).prod (measurableSet_singleton _))
  let f:=B.indicator (fun _=>1: _→ℝ)
  have fm:Measurable f:=measurable_const.indicator bm
  have integ:Integrable f (P.prod Rest):=(integrable_const (μ:=P.prod Rest) (1:ℝ)).indicator bm
  have fr:=freeze_integral F K z m₀ a f fm integ
  let Y:=fun b:Fin M→Fin N=>((fun i:active a=>centeredLift F μ (z (b i)+m₀)),fun i:inactive a=>b i)
  have id1:(fun b=>f (Y b))=(Y⁻¹'B).indicator (fun _=>1):=by funext b;by_cases hb:Y b∈B <;> simp [f,hb]
  have my:Measurable Y:=measurable_of_countable _
  have left:(∫b,f (Y b) ∂H)=H.real (Y⁻¹'B):=by rw [id1,integral_indicator (my bm)];simp
  have right(w):(∫v,f (v,w) ∂P)=(finiteGroup (active a) V h).real (U w):=by
    have idw:(fun v=>f (v,w))=(X⁻¹'U w).indicator (fun _=>1):=by
      funext v
      by_cases hv:X v∈U w
      · have hb:(v,w)∈B:=hv
        simp [f,hv,hb]
      · have hb:(v,w)∉B:=hv
        simp [f,hv,hb]
    rw [idw,integral_indicator (xm (um w))];simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    change _=((P.map X) (U w)).toReal
    rw [Measure.map_apply xm (um w)]
  change (∫b,f (Y b) ∂H)= ∫w,∫v,f (v,w) ∂P ∂Rest at fr
  simp_rw [left,right] at fr
  exact fr
end SelfNormalized.EmpiricalOrdinary.AnyBand
