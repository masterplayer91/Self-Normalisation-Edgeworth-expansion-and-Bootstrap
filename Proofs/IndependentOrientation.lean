import RelativeRowInput
import IndependentMarginalTails
import SignedRows
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

/-- Transfer from the actual vector-row sample with independent rows to a
single-coordinate iid marginal sample. Works for either endpoint convention,
including atoms. -/
theorem rowInput_marginal {q M b ρ C c:ℝ} (input:rowRelativeInput q M b ρ C c)
    {p n:ℕ} (hn:0<n)(P:RowLaw p)(j:Fin p) (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (coord:MeasurePreserving (fun y:Vec p=>y j) (P:Measure (Vec p)) ν)
    (std:standardRows P)(mom:momentBound P q M)(gap:projectedGap P 1 b ρ)(strict:Bool):
    marginalRelative n ν strict q C c:=by
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have gamma:(∫y:Vec p,(y j)^3 ∂(P:Measure _))=scalarSkew ν:=by
    rw [scalarSkew,←coord.map_eq]
    exact (integral_map (f:=fun t:ℝ=>t^3) coord.measurable.aemeasurable (measurable_id.pow_const (3:ℕ)).aestronglyMeasurable).symm
  intro x xn um wm
  let S:=ScalarTangent.scalarUpper (!strict) x
  have endpoint:S=(if strict then Ioi x else Ici x):=by cases strict <;> rfl
  have ms:MeasurableSet S:=by rw [endpoint];split <;> first | exact measurableSet_Ioi | exact measurableSet_Ici
  have mr:Measurable (Student.selfRoot (n:=n)):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
  have pmp:=measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) (fun _=>ν) (fun _=>coord)
  have transfer: (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real
      ((fun y:Fin n→Vec p=>Deletion.root (fun i=>y i j))⁻¹' S)=scalarMass n ν S:=
    congrArg ENNReal.toReal (pmp.measure_preimage (mr ms).nullMeasurableSet)
  have est:= input n p hn P j (!strict) x xn mom std gap um (by rw [gamma];exact wm)
  change |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real ((fun y:Fin n→Vec p=>Deletion.root (fun i=>y i j))⁻¹' S)-
    (1-gaussianCdf x)+(∫y:Vec p,(y j)^3 ∂(P:Measure _))*(sqrt n)⁻¹*(1+2*x^2)*density x/6|≤
    C*(1-gaussianCdf x)*(rowU q n*(1+x)^q+rowV (∫y:Vec p,(y j)^3 ∂(P:Measure _)) n*(1+x)^6) at est
  rw [transfer,endpoint,gamma] at est
  unfold skewFace
  convert est using 1 <;> ring_nf

/-- The positive strict and reflected weak moderate bounds required by the
finite-dimensional product theorem; reflection acts on the whole row and
preserves its underlying Cramér gap. -/
theorem marginalRelative_of_rowInput {q M b ρ C c:ℝ} (input:rowRelativeInput q M b ρ C c)
    {n p:ℕ} (hn:0<n)(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ) (std:standardRows P) (mom:momentBound P q M)
    (gap:projectedGap P 1 b ρ)(i:Fin p):
    marginalRelative n (μ i) true q C c ∧ marginalRelative n (reflected (μ i)) false q C c:=by
  have pf:=coordinatePreserving P μ pop i
  refine ⟨rowInput_marginal input hn P i _ pf std mom gap true,?_⟩
  let Q:=PhysicalTail.reflected P
  obtain ⟨rm,rs,rg,_⟩:=PhysicalTail.reflected_assumptions P mom std gap false (by simp)
  have pm:MeasurePreserving (fun y:Vec p=>y i) (Q:Measure (Vec p)) (reflected (μ i)):=by
    refine ⟨measurable_pi_apply i,?_⟩
    change ((P:Measure (Vec p)).map Neg.neg).map (fun y=>y i)=(μ i).map Neg.neg
    rw [←pf.map_eq,Measure.map_map (measurable_pi_apply i) measurable_neg]
    exact (Measure.map_map (μ:=(P:Measure (Vec p))) (f:=fun x:Vec p=>x i) (g:=fun y:ℝ=> -y) measurable_neg (measurable_pi_apply i)).symm
  exact rowInput_marginal input hn Q i _ pm rs rm rg false
end SelfNormalized.IndependentExpansion
