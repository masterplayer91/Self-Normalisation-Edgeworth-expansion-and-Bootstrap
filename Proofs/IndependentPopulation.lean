import NativeSignedRate
import IndependentRawSup
import IndependentOrientation
noncomputable section
namespace SelfNormalized.IndependentPopulation
open IndependentExpansion Specification Experiments RowCoefficient
open MeasureTheory Real
open scoped BigOperators

/-- Independent-coordinate refinement of the population theorem.  The two
true-law cases are evaluated under the same singleton Cramér condition.
Apart from q, M, b and rho the positive constant is universal. -/
theorem independent_two_term {q M b ρ:ℝ}(q3:3<q)(q4:q≤4)(M0:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 b ρ→
    twoTermError P A n≤C*(tailScale n p q+
       if ∀j,scalarSkew (μ j)=0 then 0 else (ell p)^3/(n:ℝ)):=by
  apply populationOfNative q3 q4 M0 (AdaptiveRestore.raw_relative q3.le q4 M0 bp r0
    (show ρ<(1+ρ)/2 by linarith) (by linarith))
  intro C c row n p hn P μ ip pop std mom gap i
  exact marginalRelative_of_rowInput row hn P μ pop std mom gap i

end SelfNormalized.IndependentPopulation
#print axioms SelfNormalized.IndependentPopulation.independent_two_term
