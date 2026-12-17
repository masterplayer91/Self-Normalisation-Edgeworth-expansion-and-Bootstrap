import PopulationSector
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient SelfNormalized.GaussianSymbols
open SelfNormalized.OperatorCylinder SelfNormalized.ProjectedSandwich SelfNormalized.ShiftedInversion
open SelfNormalized.PopulationAssembly SelfNormalized.CapFourier SelfNormalized.WildFourier
open SelfNormalized.CoarseSample SelfNormalized.GrowingGaussian SelfNormalized.RareGaussian
open SelfNormalized.Occupancy SelfNormalized.ExitSectors

theorem measurable_ratio {p n:ℕ} (τ:ℝ) (g:ℝ→ℝ) (hg:Measurable g):
    Measurable (modifiedStatistic (n:=n) (p:=p) τ g):=by
  have trunc:Measurable (truncate τ):=by
    unfold truncate
    exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const
  apply measurable_pi_lambda;intro i
  have m(j:Fin n): Measurable (fun x:Rows n p=>cutVec τ (x j) i):=
    trunc.comp ((measurable_pi_apply i).comp (measurable_pi_apply j))
  dsimp [modifiedStatistic];fun_prop

/-- The full small-projection input at every mixed hyper-rectangle, for the
single concrete signed Q_m and fixed smooth cap, after summing both possible
orientations at each selected coordinate. There is no 2^k loss. -/
theorem sampling_joint_exits {κ K b ρ:ℝ} (kpos:0<κ) (Kpos:0<K) (bpos:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃Z:ℝ,1≤Z ∧ ∀{q M:ℝ}(s:ℕ),3≤q→0≤M→2≤s→∀precision:ℝ,0<precision→
    ∃L:ℝ,0<L ∧ ∀C:ℝ,0<C→∀ᶠ d:ℝ in atTop,∀ {p k n dim:ℕ} (P:RowLaw p) (A:Mat p)
    (J:Finset (Fin p)) (I:Fin p→Set ℝ),
    0<n→0<p→0<k→J.card=k→k≤dim→(k:ℝ)≤C*d→tailScale n p q≤exp (1-d)→
    ((wScale n p)^s≤exp (1-d) ∨ (q≤4 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0))→
    standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P dim b ρ→
    (∀j,(I j).OrdConnected) → (∀j,I j⊆Icc (-sampleHeight M p d) (sampleHeight M p d)) →
    let τ:=(d*paperX n p)⁻¹
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    |(rowArray n P).real {x | J⊆violations I (modifiedStatistic τ (physCap fixedCap u) x)} -
      testedQm P τ n (physicalCap L d) A {x | J⊆violations I x}| ≤
      exp (-(precision*d))*(Z^k*(standardArray p).real {g | J⊆violations I (correlatedObservation A g)}) :=by
  classical
  obtain ⟨Z,z1,all⟩:=sampling_sector kpos Kpos bpos r0 r1
  refine ⟨Z,z1,?_⟩
  intro q M s hq m0 hs pp pp0
  obtain ⟨L,lp,cls⟩:=all s hq m0 hs pp pp0
  refine ⟨L,lp,?_⟩
  intro C cp
  filter_upwards [cls C cp] with d sectors
  intro p k n dim P A J I hn hp hk card kdim kc tail mode std mom spec fac gap ord bounds τ u
  let e:Fin k↪Fin p:=(J.orderEmbOfFin card).toEmbedding
  have er:range (e:Fin k→Fin p)=↑J:=Finset.range_orderEmbOfFin J card
  have mem (i:Fin k):e i∈J:=by change e i∈(J:Set (Fin p));rw [←er];exact mem_range_self i
  have non:J.Nonempty:=Finset.card_pos.mp (card ▸ hk)
  choose ends endpoints using (fun i=>bounded_ends (ord i) (sqrt_nonneg _) (bounds i))
  let maskS:=choices ends (e:Fin k→Fin p)
  let X:= @modifiedStatistic n p τ (physCap fixedCap u)
  let G:=correlatedObservation A
  have mg:Measurable G:=by change Measurable (fun g:Vec p=>fun j=>∑l,A j l*g l);fun_prop
  have mch:Measurable fixedCap:=fixedCap_smooth.continuous.measurable
  have mg0:Measurable (physCap fixedCap u):=(mch.comp (measurable_id.div_const u)).mul (by unfold root0;fun_prop)
  have mX:Measurable X:=measurable_ratio τ _ mg0
  let c:=Z^k*exp (-(pp*d))
  have one (z:Fin k→Bool) :
      |(rowArray n P).real (X ⁻¹' maskS z)-testedQm P τ n (physicalCap L d) A (maskS z)| ≤
      c*(standardArray p).real (G ⁻¹' maskS z) := by
    let sg:Vec k:=fun i=>if z i then 1 else -1
    let strict:Fin k→Bool:=fun i=>if z i then (ends (e i)).hiStrict else (ends (e i)).loStrict
    let t:Vec k:=fun i=>if z i then (ends (e i)).hi else -(ends (e i)).lo
    have meq:maskS z=selectOriented e sg ⁻¹' event strict t:=choices_oriented ends _ z
    have sign(i:Fin k):sg i*sg i=1:=by cases h:z i <;> norm_num [sg,h]
    have ht(i:Fin k):|t i|≤sampleHeight M p d:=by
      cases h:z i
      · simpa [t,h] using (endpoints (e i)).1
      · simpa [t,h] using (endpoints (e i)).2
    have obt:=sectors P A J e sg t strict hn hp hk mem sign non (card ▸ kdim) (card ▸ kc) kc tail mode std mom spec fac gap ht
    rw [meq]
    dsimp only at obt
    rw [boundarySourceZero] at obt
    simpa only [X,τ,u,G,c,neg_mul] using obt
  letI : IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI : IsProbabilityMeasure (rowArray n P):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨U,V,iU,iV,_,signed,_⟩:=commonSignedQm P A kpos Kpos std spec fac τ n (physicalCap L d)
  letI :=iU
  letI :=iV
  let maskG:=(fun z=>(standardArray p).real (G ⁻¹' maskS z))
  have Xs:=measure_splits (rowArray n P) X mX ends e J er
  have Us:=measure_splits U id measurable_id ends e J er
  have Vs:=measure_splits V id measurable_id ends e J er
  have Gs:=measure_splits (standardArray p) G mg ends e J er
  simp only [id_eq,Set.preimage_id_eq] at Us Vs
  have target:MeasurableSet {x|J⊆violations I x}:=by
    rw [union_choices ends e J er];exact MeasurableSet.iUnion (choices_measurable ends _)
  change abs ((rowArray n P).real {x|J⊆violations I (X x)} - _) ≤ _*(Z^k*(standardArray p).real {g|J⊆violations I (G g)})
  rw [←signed _ target,Xs,Us,Vs,Gs,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  have action (z :Fin k→Bool):(U.real (maskS z)-V.real (maskS z))=testedQm P τ n (physicalCap L d) A (maskS z) :=
    signed _ (choices_measurable ..)
  have est:=transfer (C:=c) (fun z=>(rowArray n P).real (X ⁻¹' maskS z)-(U.real (maskS z)-V.real (maskS z)))
    maskG (fun z=>by dsimp only;rw [action];exact one z)
  apply est.trans_eq
  dsimp only [maskG,c,maskS];ring
end SelfNormalized.CutProjection
end
end
