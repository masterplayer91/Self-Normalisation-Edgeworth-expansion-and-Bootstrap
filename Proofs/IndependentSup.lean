import IndependentScalarCriterion
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

theorem independentSpectrum {p:ℕ}(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P):spectralBounds P 1 1:=by
  intro u
  have cv:=(diagonalMoments P μ pop std).1
  simp only [cv,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,one_mul,pow_two,le_refl,and_self]

/-- The manuscript's exact independent-coordinate supremum, with no
matrix restriction beyond the standardized product law's identity covariance.
The two scalar estimates are sufficient for all n,p and all hyperrectangles. -/
theorem independentSupCriterion {q M C c:ℝ}(q3:3<q)(q4:q≤4)(M0:0≤M)(C0:0≤C)(c0:0<c):
    ∃D:ℝ,0<D ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→
    (∀i,marginalRelative n (μ i) true q C c ∧ marginalRelative n (reflected (μ i)) false q C c)→
    twoTermError P A n≤D*(tailScale n p q+
       if ∀j,scalarSkew (μ j)=0 then 0 else (ell p)^3/(n:ℝ)):=by
  classical
  obtain ⟨D,Dp,h⟩:=scalarCriterion (κ:=1) (K:=1) q3 q4 M0 (by norm_num) (by norm_num) C0 c0
  refine ⟨D,Dp,?_⟩
  intro n p hn hp P A μ ip pop std mom fac scalar
  let sp:=independentSpectrum P μ pop std
  apply csSup_le
  · refine ⟨_,Set.univ,?_,rfl⟩;exact ⟨fun _=>Set.univ,fun _=>inferInstance,by ext x;simp⟩
  · intro r hr;obtain ⟨B,rb,rfl⟩:=hr
    have e:=explicitTwoTerms P A B n (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) q3.le mom std sp fac (rect_measurable rb)
    by_cases z:∀j,scalarSkew (μ j)=0
    · have hB:=h n p hn hp P A μ pop std mom sp fac scalar 0 (Or.inl rfl) (fun _=>z) B rb
      simpa only [e,sub_add_eq_sub_sub,errorScale,zero_mul,zero_pow (by decide:2≠0),if_pos z] using hB
    · have hB:=h n p hn hp P A μ pop std mom sp fac scalar 1 (Or.inr rfl) (by norm_num) B rb
      simpa only [e,sub_add_eq_sub_sub,errorScale,one_mul,wSquared hp,if_neg z] using hB

end SelfNormalized.IndependentExpansion
