import IndependentSigns
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments MeasureTheory ProbabilityTheory TwoTermProducts Set
open scoped BigOperators

theorem coordinatePreserving {p}(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(j:Fin p):
    MeasurePreserving (fun x:Vec p=>x j) (P:Measure (Vec p)) (μ j):=by
  refine ⟨measurable_pi_apply _,?_⟩
  rw [pop]
  ext S hm
  rw [Measure.map_apply (measurable_pi_apply j) hm]
  let I:=fun i:Fin p=>if i=j then S else Set.univ
  have eq: (fun x:Vec p=>x j) ⁻¹' S=univ.pi I:=by
    ext x;simp [I]
  rw [eq,Measure.pi_pi]
  have ei (i:Fin p):μ i (I i)=if j=i then μ i S else 1:=by by_cases e:j=i;subst i;simp [I];simp [I,e,Ne.symm e]
  simp [ei]

theorem actualMarginalTail {n p}(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(j:Fin p)(S:Set ℝ)(ms:MeasurableSet S):
    let X:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    X.real {x:Rows n p| Student.selfRoot (fun i=>x i j)∈S}=scalarMass n (μ j) S ∧
    X.real {x:Rows n p| Student.selfRoot (fun i=> -x i j)∈S}=scalarMass n (reflected (μ j)) S:=by
  let pf:=coordinatePreserving P μ pop j
  have pn:MeasurePreserving (fun t:ℝ=> -t) (μ j) (reflected (μ j)):=⟨measurable_neg,rfl⟩
  have npr:=pn.comp pf
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have mp:=measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) (fun _=>μ j) (fun _=>pf)
  have mn:=measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) (fun _=>reflected (μ j)) (fun _=>npr)
  have mr:Measurable (Student.selfRoot (n:=n)):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
  exact ⟨congrArg ENNReal.toReal (mp.measure_preimage (mr ms).nullMeasurableSet),
    congrArg ENNReal.toReal (mn.measure_preimage (mr ms).nullMeasurableSet)⟩

end SelfNormalized.IndependentExpansion
