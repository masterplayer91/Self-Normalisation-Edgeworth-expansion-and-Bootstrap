import NativeScalarWindow
import IndependentSup
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

/-- Exact Cramér product refinement after a singleton-row calculation. -/
theorem populationOfNative {q M b ρ:ℝ}(q3:3<q)(q4:q≤4)(M0:0≤M)
    (native:nativeRelativeInput q M b ρ)
    (orient:∀C c:ℝ,rowRelativeInput q M b ρ C c→
       ∀{n p:ℕ},0<n→∀(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
       (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→projectedGap P 1 b ρ→
       ∀i,marginalRelative n (μ i) true q C c ∧ marginalRelative n (reflected (μ i)) false q C c):
    ∃D:ℝ,0<D ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 b ρ→
    twoTermError P A n≤D*(tailScale n p q+
       if ∀j,scalarSkew (μ j)=0 then 0 else (ell p)^3/(n:ℝ)):=by
  obtain ⟨C,c,Cp,cp,row⟩:=rowInputOfNative q3.le M0 native
  obtain ⟨D,Dp,sup⟩:=independentSupCriterion q3 q4 M0 Cp.le cp
  refine ⟨D,Dp,?_⟩
  intro n p hn hp P A μ ip pop std mom fac gap
  exact sup n p hn hp P A μ pop std mom fac (orient C c row hn P μ pop std mom gap)

end SelfNormalized.IndependentExpansion
