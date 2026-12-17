import PlainNativeIntegrability
import MovingCenterDifference
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- No leading-jet integrability or conditional approximation hypothesis.
The cap and the covariance class are fixed before the omission weights,
parent, and its (possibly diverging) sixth-moment budget. -/
theorem native_moving_center_price {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (dg:∀e∈K,∀i,e.1 i i=1)(hd:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))
    (cap:∀e∈K,q (e.1,e.2.2)<C)(qr:ContDiff ℝ 7 q):
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→∀a:ℝ,
      let s:FisherState (p+1):=(correl P,a)
      let e:=bareNuisance s;let g:=frozenNuisance q e
      let D:=fun j:ℕ=>plainReference j C q e;let F:=fun j:ℕ=>plainReference j C Prod.snd g
      let μ:=rankCoupling P;let X:=fun x:RankDraw (p+1)=>x.1
      e∈K→q=ᶠ[𝓝 s]scatterRadius (p+1)→∀(A:Mat (p+1)),A*A.transpose=correl P→
      let Y:=fun x:RankDraw (p+1)=>A.mulVec x.2
      |finiteRankCenter D μ X Y s.1 z t-finiteRankCenter F μ X Y s.1 z t-
        finiteCorrection P (universalScalar s) (universalFourth s) (universalPair s) z t|≤B*z^2*(1+M):=by
  let fr:=frozenNuisance q
  let G:=fr '' K
  have cs:Continuous fr:=continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk (qr.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have kg:IsCompact G:=hk.image cs
  have dG:∀e∈G,∀i,e.1 i i=1:=by rintro e ⟨u,hu,rfl⟩;exact dg u hu
  have hG:∀e∈G,0<Matrix.det e.2.1:=by rintro e ⟨u,hu,rfl⟩;exact hd u hu
  have pG:∀e∈G,0<e.2.2:=by rintro e ⟨u,hu,rfl⟩;exact qp u hu
  have cG:∀e∈G,e.2.2<C:=by rintro e ⟨u,hu,rfl⟩;exact cap u hu
  have dm:=plain_integrable_native C q K hk dg hd qp cap qr
  have df:=plain_integrable_native C Prod.snd G kg dG hG pG cG contDiff_snd
  obtain ⟨L,lp,pr⟩:=moving_center_price C q K hk dg hd qp cap qr
  obtain ⟨J,jp,budget⟩:=coupled_radius_sixth (p:=p+1)
  refine ⟨L*(1+J),by positivity,?_⟩
  filter_upwards [dm,df,pr] with z im iz phys
  intro t ht P M mp std mom a s e g D F μ X he eq A fac Y
  obtain ⟨iv,ub⟩:=budget P mp std mom A fac
  let W:=fun u:RankDraw (p+1)=>rowRadius s.1 u.1 (A.mulVec u.2)
  change (∫u,rowRadius (A*A.transpose) u.1 (A.mulVec u.2)^6 ∂μ)≤J*(1+M) at ub
  rw [fac] at ub iv
  obtain ⟨d1,d2,d4,d33⟩:=im e he P mp std mom A fac fac
  obtain ⟨f1,f2,f4,f33⟩:=iz g (mem_image_of_mem fr he) P mp std mom A fac fac
  have H:=phys t ht s he eq P mom A (iv 6 (by decide)) d1 d2 f1 f2 d4 f4 d33 f33
  apply H.trans
  change L*z^2*(1+∫u,W u^6 ∂μ)≤L*(1+J)*z^2*(1+M)
  have grow:1+(∫u,W u^6 ∂μ)≤(1+J)*(1+M):=by change (∫u,W u^6 ∂μ)≤_ at ub;linarith only [ub,mp]
  calc _≤L*z^2*((1+J)*(1+M)):=mul_le_mul_of_nonneg_left grow (mul_nonneg lp (sq_nonneg z))
       _=_:=by ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_moving_center_price
