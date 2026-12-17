import SelfNormalized.Section822SmallOrder
import SelfNormalized.Section822SmallAlgebra
import SelfNormalized.Section822SmallScale
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}

/-- Simultaneously satisfy the exponential-moment and variation requirements
of Limits at the actual growing order. Constants are independent of n,p,k. -/
theorem limits_last {A E L M ρ:ℝ} (a1:1≤A) (e1:1≤E) (ln:0≤L)
    (mn:0≤M) (rn:0≤ρ) (ru:ρ<1) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
      1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
      let K:=(k:ℝ)*A
      let B:=E*rate n p^2/n
      let c:=(k:ℝ)/32
      tax n (K*√(logSize n p)) B c (Motion.price k L M)≤1/n ∧
      variation c (2*(K*√(logSize n p))/√n) B * Motion.price k L M ≤ (1-ρ)/8 := by
  have ap:0<A:=by linarith
  have ep:0<E:=by linarith
  have c0:0<cost 0:=by linarith only [(cost_big 0).1]
  let F:=(2*A)^3+E
  let H:=L+2+2*M
  let J:=(1-ρ)/8
  have fp:0<F:=by unfold F; positivity
  have hp:0<H:=by unfold H; positivity
  have jp:0<J:=by unfold J; linarith
  obtain ⟨δ₁,d1,s1⟩:=order_small fp 3
  obtain ⟨δ₂,d2,s2⟩:=order_small
    (show 0<260*cost 0*F*H/J by positivity) 5
  refine ⟨min 1 (min δ₁ δ₂),by positivity,?_⟩
  intro n p k _ _ kl ku sr
  have rp:=positive_rate n p
  obtain ⟨r1,r2⟩:=le_min_iff.mp sr
  obtain ⟨r3,r4⟩:=le_min_iff.mp r2
  have z1:=s1 n p k kl ku r3
  have z2:=s2 n p k kl ku r4
  let x:ℝ:=k+1
  let y:=exp (x/16)
  let z:=F*x^3*rate n p
  have xp:0<x:=by unfold x; positivity
  have y1:1≤y:=Real.one_le_exp (by positivity)
  have yp:0<y:=lt_of_lt_of_le zero_lt_one y1
  have zn:0≤z:=by unfold z; positivity
  have small:z≤1:=by
    calc
      _ ≤ z*y:=le_mul_of_one_le_right zn y1
      _ = F*x^3*y*rate n p:=by unfold z; ring
      _ ≤ 1:=z1
  have pc:Motion.price k L M≤H*x^2:=small_price k ln mn
  have q:260*(cost 0*y)*z*Motion.price k L M≤J:=by
    calc
      _ ≤ 260*(cost 0*y)*z*(H*x^2):=mul_le_mul_of_nonneg_left pc (by positivity)
      _ = (260*cost 0*F*H/J*x^5*y*rate n p)*J:=by unfold z; field_simp; ring
      _ ≤ J:=mul_le_of_le_one_left jp.le z2
  obtain ⟨vz,v3,bz⟩:=small_scale (n:=n) (p:=p) k a1 e1 r1
  have v1:=vz.trans small
  have pn:0≤Motion.price k L M:=by unfold Motion.price; positivity
  exact small_both (by positivity) (by positivity) pn v1 vz v3 bz (small_cost k) q rn
end OrdinaryWildThreeHalves.EvenFit.Signed
