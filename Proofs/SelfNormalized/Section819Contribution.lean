import SelfNormalized.Section819Domination
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

/-- The two data-dependent tests have the same decision up to a cubic
probability and the event that the linear Gram shift dominates the
distance from the population quantile. -/
theorem switching_bound (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8):
    ∃K d:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    (sample P n).real (changed ν a (factorRadius A a)) ≤
      (sample P n).real (dominatesRank P A c a d) + K*(logSize n p^3/n):=by
  have ep:=h.eta_pos
  obtain ⟨N,n1,iv⟩:=radius_comparison (h.lower.trans_le h.ordered) ep h.eta_lt
  obtain ⟨K,d₀,kp,d₀p,_,cross⟩:=gram_rank_crossing h cp cu (by linarith:1≤2*N)
  obtain ⟨B₀,d₁,Z,z,V,Y,J,bp,d₁p,d₁u,_,_,_,_,q⟩:=conditional_gram_expansion h cp cu
  let d:=min d₀ d₁
  have dp:0<d:=lt_min d₀p d₁p
  have du:d≤η/2:=(min_le_right ..).trans d₁u
  refine ⟨K+B₀+B₀/(d/2),d,by positivity,dp,du,?_⟩
  intro n p _ _ P A data fac a ha
  let s:=factorRadius A a
  have hit:curve A s=a:=reference_level P A data.std fac ep ha
  have sc:curve A s∈Icc η (1-η):=by rw [hit];exact ha
  obtain ⟨E,ee,out⟩:=cross n p P A data fac s sc
  let W:=quadraticWidth (n:=n) P A c s Z z V Y J
  obtain ⟨F,ff,charge,est⟩:=q n p P A data fac s sc
  let H:={x|d/2≤W x}
  let R:=logSize n p^3/n
  let μ:=sample P n
  have hb:μ.real H≤B₀*R/(d/2):=charge.large (half_pos dp)
  have price:μ.real ((E∪F)∪H)≤(K+B₀+B₀/(d/2))*R:=by
    refine (measureReal_union_le ..).trans ((add_le_add ((measureReal_union_le ..).trans
      (add_le_add ee ff)) hb).trans_eq ?_)
    unfold R;ring
  simp only [hit] at out est
  let T:=dominatesRank (n:=n) P A c a d
  have sub:changed ν a s ⊆ T ∪ ((E∪F)∪H):=by
    intro x bad
    by_cases b:x∈(E∪F)∪H
    · exact Or.inr b
    left
    by_cases v:∃t:ℝ,0<t ∧ |curve A t-a|≤d ∧ d/2 ≤ |gramRank P A c x t-curve A t|
    · exact Or.inl v
    right
    have w:W x<d/2:=lt_of_not_ge (fun z=>b (Or.inr z))
    have f(t:ℝ)(ht:|curve A t-a|≤d):0<t ∧ |wildCDF ν t x-curve A t|<d:=by
      have g:=est x (fun z=>b (Or.inl (Or.inr z))) t (ht.trans (min_le_right ..))
      have sm: |gramRank P A c x t-curve A t|<d/2:=lt_of_not_ge (fun z=>v ⟨t,g.1,ht,z⟩)
      have u:|wildCDF ν t x-gramRank P A c x t|<d/2:=g.2.trans_lt w
      exact ⟨g.1,(abs_sub_le _ (gramRank P A c x t) _).trans_lt (by linarith only [u,sm])⟩
    let m:=maximum .absolute x
    have near:|curve A m-a|≤d:=switch_near data.std fac ep ha hit dp du x bad f
    have mp:0<m:=(f m near).1
    have inv:=iv p P A (Move.design data) fac s sc m (by rw [hit];exact near.trans du)
    rw [hit] at inv
    have u:=out x (fun z=>b (Or.inl (Or.inl z))) m (near.trans (min_le_left ..))
    exact ⟨mp,near,correction_needed (zero_lt_one.trans_le n1) x
      (switch_at_max h.weights.1 A (ep.trans_le ha.1) (by linarith only [ha.2,ep]:a<1) hit x bad mp)
      inv u.2⟩
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl price))

end OrdinaryWildThreeHalves.EvenFit
