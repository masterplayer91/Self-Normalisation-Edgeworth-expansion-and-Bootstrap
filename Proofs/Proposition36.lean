import EmpiricalSharpClass
open Real MeasureTheory Filter Set
open scoped BigOperators Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalManuscript
open Experiments Specification EmpiricalEndpoint EmpiricalRankEvents FractionalClass EmpiricalSharpClass EmpiricalSharpParameters

private theorem upper_one {n p:ℕ}(P:RowLaw p)(accept:Rows n p→ℝ→Prop){η:ℝ}
 (ep:0<η)(eh:η<1/2):uniformError P accept η≤1:=by
 letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
 letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
 apply csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _)
 rintro _ ⟨a,ha,rfl⟩
 have hu:coverage P accept a≤1:=by unfold coverage;exact measureReal_le_one
 have hl:0≤coverage P accept a:=ENNReal.toReal_nonneg
 exact abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩

/-- Proposition 3.6, including its extension to 2 < q < 3.
The class is the family of standardized symmetric three-normal mixtures
in EmpiricalSharpClass.Family. Both suprema concern actual unconditional
coverage of exact, full-sample empirical bootstrap rules. -/
theorem proposition_3_6 {q η:ℝ}(hq:2<q)(ep:0<η)(eh:η<1/2):
 ∃M b c:ℝ,0<b ∧ 0<c ∧
 (∀Q∈Family q,standardRows Q ∧ momentBound Q q M ∧
   SharpArbitraryMarks.hasSmoothSymmetricMarginals Q ∧
   ∀d:ℕ,d∈({2,3,4}:Finset ℕ)→liftGap Q d b (3/4)) ∧
 ∃N:ℕ,∀(n:ℕ)[NeZero n],N≤n→∀j:Method,
 c*(n:ℝ)^(1-q/2)≤sSup ((fun Q=>uniformError Q (rule (n:=n) j η) η) '' Family q):=by
 obtain ⟨b,bp,B⟩:=EmpiricalSharpClass.common hq
 obtain ⟨K,c,a,kp,cp,ha,H⟩:=EmpiricalMixtureLower.actual hq ep eh
 obtain ⟨N,Nlarge⟩:=eventually_atTop.1 H
 refine ⟨_,b,c,bp,cp,B,N+2,?_⟩
 intro n inst nn j
 obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
 let n:=m+1
 have n2:2≤n:=by dsimp [n];omega
 have hm:=Nlarge m (by omega)
 let A:=K*sqrt n
 let u:=K^(-q)*(n:ℝ)^(-q/2)
 obtain ⟨hu,L⟩:=hm
 have pr:=params kp hq n2
 change 1≤A ∧ 0≤u ∧ u≤1/2 ∧ u*A^q≤1 at pr
 let E:=fun Q:RowLaw 1=>uniformError Q (rule (n:=n) j η) η
 have bdd:BddAbove (E '' Family q):=⟨1,by rintro _ ⟨Q,_,rfl⟩;exact upper_one _ _ ep eh⟩
 have bound (r:ℝ)(r0:0≤r)(r1:r≤1)(rh:r≤1/2)(rq:r*A^q≤1):
    |coverage (EmpiricalMixtureLower.P A r r1) (rule (n:=n) j η) a-a|≤sSup (E '' Family q):=by
   let P:=EmpiricalMixtureLower.P A r r1
   let Q:=stdRow 1 r A r0 r1
   have mem:Q∈Family q:=⟨A,r,r0,r1,pr.1,rh,rq,rfl⟩
   have e:=EmpiricalStandardClass.scale_eq P r0 r1 (EmpiricalScalarIdentity.projection A r r0 r1)
   have s:0<sigma r A:=zero_lt_one.trans_le (sigma_ge_one r0)
   have cov:=positive_scale_coverage (n:=n) P (fun _=>1/sigma r A) (fun _=>by positivity) j ep eh.le ha
   rw [e] at cov
   change |coverage P _ a-a|≤_
   rw [←cov]
   exact (point_le_error Q _ ep.le ha).trans (le_csSup bdd ⟨Q,mem,rfl⟩)
 exact (L j).trans (max_le (bound 0 (by norm_num) (by norm_num) (by norm_num) (by simp)) (bound u pr.2.1 hu pr.2.2.1 pr.2.2.2))
end SelfNormalized.EmpiricalManuscript
#print axioms SelfNormalized.EmpiricalManuscript.proposition_3_6
