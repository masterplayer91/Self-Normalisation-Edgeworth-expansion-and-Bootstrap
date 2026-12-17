import NativeRankOmission
import AdmissibleNuisance
import BinomialRankCorrection
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalPrepivot EmpiricalPrice
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

/-- At the actual leave-row weights, uniformly in the admissible population,
the moving-radius finite signed Gaussian center exceeds its frozen counterpart
by the one common bootstrap rank bias divided by n, to order n⁻² M₆. -/
theorem canonical_center_difference {p}(C:ℝ)(q:FisherState (p+1)→ℝ){κ Λ η:ℝ}(kp:0<κ)(lp:0<Λ)(ep:0<η)
    (qr:ContDiff ℝ 7 q)(qpos:∀s,0<q s)(cc:∀s,q s<C)
    (ge:∀s∈spectralClass (p+1) κ Λ η 1,q=ᶠ[𝓝 s]scatterRadius (p+1)):
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→
      momentBound P 6 M→spectralBounds P κ Λ→∀a∈Icc η (1-η),∀A:Mat (p+1),A*A.transpose=correl P→
      let s:FisherState (p+1):=(correl P,a);let e:=bareNuisance s;let g:=frozenNuisance q e
      let D:=fun j:ℕ=>plainReference j C q e;let F:=fun j:ℕ=>plainReference j C Prod.snd g
      let μ:=rankCoupling P;let X:=fun x:RankDraw (p+1)=>x.1;let Y:=fun x:RankDraw (p+1)=>A.mulVec x.2
      let h:=(sqrt (n:ℝ))⁻¹;let z:=h^2;let t:ℝ:=(n.choose 2:ℝ)*h^6
      |finiteRankCenter D μ X Y s.1 z t-finiteRankCenter F μ X Y s.1 z t-universalBias s P/(n:ℝ)|≤B*(1+M)/(n:ℝ)^2:=by
  let K:=nuisanceClass (p+1) κ Λ η
  let S:=spectralClass (p+1) κ Λ η 1
  have kc:IsCompact K:=nuisance_class_compact kp lp ep
  have sc:IsCompact S:=spectralClass_compact ..
  have dg(e)(he:e∈K):∀i,e.1 i i=1:=(nuisance_class_data kp lp ep he).2.1
  have hd(e)(he:e∈K):0<Matrix.det e.2.1:=(nuisance_class_data kp lp ep he).2.2.1
  have gc(i j:Slots (p+1) 3):ContinuousOn (fun e:FisherState (p+1)=>universalPair e i j) S:=
    fun s hs=>(spectral_rank_symbol 1 kp lp ep s hs).2.2 i j |>.continuousAt.continuousWithinAt
  obtain ⟨H,hp,active⟩:=native_moving_center_price C q K kc dg hd (fun e _=>qpos _) (fun e _=>cc _) qr
  obtain ⟨J,jp,bin⟩:=uniform_finite_correction S sc universalPair gc
  let z:=fun n:ℕ=>(n:ℝ)⁻¹
  have zz:Tendsto z atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨1+H+J,by positivity,?_⟩
  filter_upwards [zz.eventually active] with n ff
  intro _ P M mp std mom sp a ha A fac s e g D F μ X Y h zn t
  have npos:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have zval:zn=z n:=by dsimp [zn,h,z];rw [inv_pow,sq_sqrt npos.le]
  have scal:(n:ℝ)*h^2=1:=by change (n:ℝ)*zn=1;rw [zval];exact mul_inv_cancel₀ npos.ne'
  obtain ⟨ti,ts⟩:=binomial_two_rank scal
  change t∈Icc 0 zn at ti;change 2*t=zn-zn^2 at ts
  have data:=canonical_nuisance P kp lp ep ha std sp
  have m:=ff t (zval ▸ ti) P mp std mom a data.2.1 (ge s data.1) A fac
  rw [←zval] at m
  have b:=bin s data.1 P mp mom (universalScalar s) (universalFourth s) zn t ts
  let c:=finiteCorrection P (universalScalar s) (universalFourth s) (universalPair s) zn t
  let d:=finiteRankCenter D μ X Y s.1 zn t-finiteRankCenter F μ X Y s.1 zn t
  change |d-c|≤H*zn^2*(1+M) at m
  change |c-zn*universalBias s P|≤J*(1+M)*zn^2 at b
  change |d-universalBias s P/(n:ℝ)|≤_
  rw [show universalBias s P/(n:ℝ)=zn*universalBias s P by rw [zval];dsimp [z];ring]
  have t1:=abs_sub_le d c (zn*universalBias s P)
  apply t1.trans ((add_le_add m b).trans _)
  rw [zval];dsimp only [z];rw [inv_pow]
  let u:ℝ:=(1+M)/(n:ℝ)^2
  have un:0≤u:=div_nonneg (by linarith) (sq_nonneg _)
  calc
    _=(H+J)*u:=by dsimp only [u];ring
    _≤(1+H+J)*u:=mul_le_mul_of_nonneg_right (by linarith) un
    _=_:=by dsimp only [u];ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.canonical_center_difference
