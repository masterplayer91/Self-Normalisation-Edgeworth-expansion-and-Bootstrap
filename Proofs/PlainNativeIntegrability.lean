import FiniteCenterIdentity
import NativeLeadingIntegrability
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

theorem plain_integrable_native {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (dg:∀e∈K,∀i,e.1 i i=1)(hd:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))
    (cap:∀e∈K,q (e.1,e.2.2)<C)(qr:ContDiff ℝ 7 q):
    ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      ∀(A:Mat (p+1)),A*A.transpose=correl P→(A*A.transpose:Entries (p+1))=e.1→
      let D:=fun j:ℕ=>plainReference j C q e
      let μ:=rankCoupling P
      centerIntegrable D P A e.1 z ∧ centerIntegrable D P A e.1 0 ∧
      (∀b,Integrable (rankRow4 1 C q e A b) μ) ∧ (∀b d,Integrable (rankRow33 2 C q e A b d) (μ.prod μ)):=by
  let zc:=fun _:FisherState (p+1)=>(0:ℝ)
  let zk:=fun _:FisherState (p+1)=>(0:Tensor (p+1) 4)
  let zg:=fun _:FisherState (p+1)=>(0:Slots (p+1) 3→Slots (p+1) 3→ℝ)
  have s4:=native_leading_integrability 4 0 (by decide) (by decide) 1 C q zc zk zg K hk dg hd qp cap (qr.of_le (by decide)) contDiff_const (fun _=>contDiff_const) (fun _ _=>contDiff_const)
  have s33:=native_leading_integrability 3 3 (by decide) (by decide) 2 C q zc zk zg K hk dg hd qp cap qr contDiff_const (fun _=>contDiff_const) (fun _ _=>contDiff_const)
  have o4:=s4.self_of_nhds;have o33:=s33.self_of_nhds
  filter_upwards [s4,s33] with z hz hu
  intro e he P M mp std mom A fac er D μ
  let four:=fun v b (u:RankDraw (p+1))=>paramRows 4 0 (D 1) (v,(drawnRow e.1 A u b,chosenRow e.1 0 0 false))
  let pair:=fun v b d (u:RankDraw (p+1)×RankDraw (p+1))=>paramRows 3 3 (D 2) (v,(drawnRow e.1 A u.1 b,drawnRow e.1 A u.2 d))
  have comb(v:ℝ)(f:∀b,Integrable (four v b) μ)(g:∀b d,Integrable (pair v b d) (μ.prod μ)):centerIntegrable D P A e.1 v:=by
    constructor
    · change Integrable (fun u:RankDraw (p+1)=>fourthRemainder (D 1) e.1 0 v u.1 (A.mulVec u.2)) μ
      simp only [fourthRemainder,lin,Pi.zero_apply,zero_mul,sum_const_zero,sub_zero]
      exact (f true).sub (f false)
    · change Integrable (fun u:RankDraw (p+1)×RankDraw (p+1)=>pairedRemainder (D 2) e.1 0 v u.1.1 u.2.1 (A.mulVec u.1.2) (A.mulVec u.2.2)) (μ.prod μ)
      simp only [pairedRemainder,bil,Pi.zero_apply,zero_mul,sum_const_zero,sub_zero,add_zero]
      exact (((g true true).sub (g false true)).sub (g true false)).add (g false false)
  have f(b):Integrable (four 0 b) μ:=by simpa only [four,D,Nat.cast_one,μ] using (o4 e he P mp std mom A fac er b false).1
  have g(b d):Integrable (pair 0 b d) (μ.prod μ):=(o33 e he P mp std mom A fac er b d).2
  refine ⟨comb z (fun b=>?_) (fun b d=>(hu e he P mp std mom A fac er b d).2),comb 0 f g,fun b=>?_,g⟩
  · simpa only [four,D,Nat.cast_one,μ] using (hz e he P mp std mom A fac er b false).1
  · simpa only [four,D,Nat.cast_one,μ] using f b

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.plain_integrable_native
