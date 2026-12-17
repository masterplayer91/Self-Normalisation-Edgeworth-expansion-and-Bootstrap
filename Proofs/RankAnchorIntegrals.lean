import NativeSignedRankRows
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

def rankSigned4 {p}(F:Bool→RankDraw p→ℝ)(x:RankDraw p):ℝ:=F true x-F false x
def rankSigned33 {p}(F:Bool→Bool→RankDraw p×RankDraw p→ℝ)(x:RankDraw p×RankDraw p):ℝ:=F true true x-F false true x-F true false x+F false false x

theorem ref_raw_radius {p}(j C:ℝ)(q:FisherState p→ℝ)(s:FisherState p)(A:Mat p)(dg:∀i,s.1 i i=1)
    (ge:q=ᶠ[𝓝 s]scatterRadius p)(qp:0<q s)(cap:q s<C)(x:RankDraw p):
    rankRow4 j C q (bareNuisance s) A false x=
    rankRow4 j C Prod.snd (frozenNuisance q (bareNuisance s)) A false x:=by
  let e:=bareNuisance s;let other:=chosenRow s.1 0 0 false
  exact (single_reference_radial j C q e dg ge qp cap (A.mulVec x.2) other).trans (congrArg (rowCoefficient 4 0) (bare_constant_trial j C e (q s) _))

theorem true_rankfour {p}(j C:ℝ)(q:FisherState p→ℝ)(s:FisherState p)(A:Mat p)
    (dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))(qr:ContDiffAt ℝ 6 q s)(qp:0<q s)(cap:q s<C)(x:RankDraw p):
    rankRow4 j C q (bareNuisance s) A true x-
    rankRow4 j C Prod.snd (frozenNuisance q (bareNuisance s)) A true x=lin (rankFourth q s) (mark 4 x.1):=by
  let e:=bareNuisance s;let f:=frozenNuisance q e
  let u:=chosenRow s.1 x.1 0 true
  have m:rankRow4 j C q e A true x=rowCoefficient 4 0 (genuineOmission j C q e x.1 0):=
    bare_unseen_row j C q e u _ _
  have z:rankRow4 j C Prod.snd f A true x=rowCoefficient 4 0 (genuineOmission j C Prod.snd f x.1 0):=
    bare_unseen_row j C Prod.snd f u _ _
  rw [m,z]
  exact (genuine_rank_bias_parts C j q s x.1 0 dg hd qr qp cap).1

theorem signed_one_anchor {p}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(j C:ℝ)(q:FisherState p→ℝ)(s:FisherState p)(A:Mat p)
    (dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))(qr:ContDiffAt ℝ 6 q s)(qp:0<q s)(cap:q s<C)(ge:q=ᶠ[𝓝 s]scatterRadius p)
    (im:∀b,Integrable (rankRow4 j C q (bareNuisance s) A b) (rankCoupling P))
    (ifz:∀b,Integrable (rankRow4 j C Prod.snd (frozenNuisance q (bareNuisance s)) A b) (rankCoupling P)):
    (∫x,rankSigned4 (rankRow4 j C q (bareNuisance s) A) x ∂rankCoupling P)-
    (∫x,rankSigned4 (rankRow4 j C Prod.snd (frozenNuisance q (bareNuisance s)) A) x ∂rankCoupling P)=
      lin (rankFourth q s) (moment P 4):=by
  let m:=rankRow4 j C q (bareNuisance s) A
  let f:=rankRow4 j C Prod.snd (frozenNuisance q (bareNuisance s)) A
  have id(x):rankSigned4 m x-rankSigned4 f x=lin (rankFourth q s) (mark 4 x.1):=by
    unfold rankSigned4;rw [show m false x=f false x from ref_raw_radius j C q s A dg ge qp cap x]
    linarith only [true_rankfour j C q s A dg hd qr qp cap x]
  change (∫x,rankSigned4 m x ∂rankCoupling P)-(∫x,rankSigned4 f x ∂rankCoupling P)=_
  rw [←integral_sub (f:=rankSigned4 m) (g:=rankSigned4 f) ((im true).sub (im false)) ((ifz true).sub (ifz false))]
  simp_rw [id]
  rw [show rankCoupling P=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p) from rfl,integral_fun_fst (fun y=>lin (rankFourth q s) (mark 4 y)),measureReal_univ_eq_one,one_smul]
  exact fourth_contract P mom _

theorem observe_two_int {p}(P:RowLaw p)(f:Vec p×Vec p→ℝ)(mf:Measurable f):
    (∫u:RankDraw p×RankDraw p,f (u.1.1,u.2.1) ∂(rankCoupling P).prod (rankCoupling P))=
    ∫z,f z ∂(P:Measure (Vec p)).prod P:=by
  let h:RankDraw p→Vec p:=Prod.fst
  have m:MeasurePreserving h (rankCoupling P) (P:Measure (Vec p)):=⟨measurable_fst,by simp [h,rankCoupling]⟩
  have Q:=m.prod m
  have z:=integral_map (μ:=(rankCoupling P).prod (rankCoupling P)) Q.measurable.aemeasurable mf.aestronglyMeasurable
  rw [Q.map_eq] at z;exact z.symm

theorem signed_two_anchor {p}(P:RowLaw (p+1)){M:ℝ}(mom:momentBound P 6 M)(j C:ℝ)(q:FisherState (p+1)→ℝ)
    (s:FisherState (p+1))(A:Mat (p+1))(dg:∀i,s.1 i i=1)(hd:0<Matrix.det (invEntries s.1))(qm:Measurable q)
    (qr:ContDiffAt ℝ 6 q s)(qp:0<q s)(cap:q s<C)
    (im:∀b d,Integrable (rankRow33 j C q (bareNuisance s) A b d) ((rankCoupling P).prod (rankCoupling P)))
    (ifz:∀b d,Integrable (rankRow33 j C Prod.snd (frozenNuisance q (bareNuisance s)) A b d) ((rankCoupling P).prod (rankCoupling P))):
    (∫x,rankSigned33 (rankRow33 j C q (bareNuisance s) A) x ∂(rankCoupling P).prod (rankCoupling P))-
    (∫x,rankSigned33 (rankRow33 j C Prod.snd (frozenNuisance q (bareNuisance s)) A) x ∂(rankCoupling P).prod (rankCoupling P))=
      2*bil (rankPair q s) (moment P 3) (moment P 3):=by
  let e:=bareNuisance s;let g:=frozenNuisance q e
  let m:=rankRow33 j C q e A;let f:=rankRow33 j C Prod.snd g A
  let μ:=(rankCoupling P).prod (rankCoupling P)
  have intSigned (z:Bool→Bool→RankDraw (p+1)×RankDraw (p+1)→ℝ)(hi:∀b d,Integrable (z b d) μ):
    (∫x,rankSigned33 z x ∂μ)=(∫x,z true true x ∂μ)-(∫x,z false true x ∂μ)-(∫x,z true false x ∂μ)+(∫x,z false false x ∂μ):=by
    unfold rankSigned33
    rw [integral_add (f:=fun x=>z true true x-z false true x-z true false x) (g:=z false false) (((hi true true).sub (hi false true)).sub (hi true false)) (hi false false),integral_sub (f:=fun x=>z true true x-z false true x) (g:=z true false) ((hi true true).sub (hi false true)) (hi true false),integral_sub (hi true true) (hi false true)]
  have m0(b d:Bool)(h:b=false∨d=false):(∫u,m b d u ∂μ)=0:=native_ref_modes j C q e A P dg hd qm qr qp cap b d h (im b d)
  have f0(b d:Bool)(h:b=false∨d=false):(∫u,f b d u ∂μ)=0:=native_ref_modes j C Prod.snd g A P dg hd measurable_snd contDiffAt_snd qp cap b d h (ifz b d)
  change (∫u,rankSigned33 m u ∂μ)-(∫u,rankSigned33 f u ∂μ)=_
  rw [intSigned m im,intSigned f ifz,m0 false true (Or.inl rfl),m0 true false (Or.inr rfl),m0 false false (Or.inl rfl),
    f0 false true (Or.inl rfl),f0 true false (Or.inr rfl),f0 false false (Or.inl rfl)]
  simp only [sub_zero,add_zero]
  rw [←integral_sub (f:=m true true) (g:=f true true) (im true true) (ifz true true)]
  let K:=fun u:Vec (p+1)×Vec (p+1)=>bil (rankPair q s) (mark 3 u.1) (mark 3 u.2)
  have eq(u):m true true u-f true true u=2*K (u.1.1,u.2.1):=
    (genuine_rank_bias_parts C j q s u.1.1 u.2.1 dg hd qr qp cap).2
  simp_rw [eq];rw [integral_const_mul]
  have mk:Measurable K:=by unfold K bil mark;fun_prop
  rw [observe_two_int P K mk];congr 1;exact cubic_contract P mom _
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.signed_one_anchor
#print axioms SelfNormalized.CubeDensityChart.signed_two_anchor
