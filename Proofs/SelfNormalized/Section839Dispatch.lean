import SelfNormalized.Section839TailFouTrials
import SelfNormalized.Section839Coverage
import SelfNormalized.Section839Freeze
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open Base
open EvenFit.One.Refit (Gap3 cubic_gap)
open Response (rootCost tolerance stretch)
set_option maxHeartbeats 9500000

def screen (B M κ K η c γ:ℝ):=
  max (1+|jointCoef M B|) (max (minSchedule B M κ (slopeCap κ K η c) γ ((1+Response.factor η)^2))
    (4*widthBudget M κ K η B c (heightCap B M κ K η c)))

def coverBase (B M κ K η c γ:ℝ):=
  let X:=heightCap B M κ K η c
  let W:=widthBudget M κ K η B c X
  max (envCap B M κ K η c)
    (max (minCover B M κ K (slopeCap κ K η c) γ ((1+Response.factor η)^2))
      (transportBase κ η (colCap B M κ K η c) W (c*X)))

theorem screen_bounds (B M κ K η c γ:ℝ):
    let L:=screen B M κ K η c γ
    1≤L ∧ jointCoef M B<L:=by
  have a:1+|jointCoef M B|≤screen B M κ K η c γ:=le_max_left _ _
  exact ⟨by linarith [abs_nonneg (jointCoef M B)],by linarith [le_abs_self (jointCoef M B)]⟩

theorem batch_verified [NeZero n] [NeZero p] {γ δ:ℝ}
    (w:Calibrated n P F M κ K η c a s f) (mn:0≤M) (wt:boundedWeights ν B)
    (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1) (bo:1≤B)
    (gp:0<γ) (gap:Gap3 ν γ) (hn:0≤H):
    batch P F ν n s f B M κ K η c (screen B M κ K η c γ)
      (2*coverBase B M κ K η c γ) H δ:=by
  unfold batch
  intro D R W l ω b X x ok rb _ tiny cb cov
  let U:=coverBase B M κ K η c γ
  let L:=screen B M κ K η c γ
  have ue:envCap B M κ K η c≤U:=le_max_left _ _
  have lb:1≤L:=(screen_bounds ..).1
  have sched:minSchedule B M κ (slopeCap κ K η c) γ ((1+Response.factor η)^2)≤L:=
    le_trans (le_max_left ..) (le_max_right ..)
  have uc:minCover B M κ K (slopeCap κ K η c) γ ((1+Response.factor η)^2)≤U:=
    le_trans (le_max_left ..) (le_max_right ..)
  have cl:4*widthBudget M κ K η B c X≤L:=le_trans (le_max_right ..) (le_max_right ..)
  refine trials_of_freeze w mn wt mm bo gp gap hn lb ue sched uc cl ok rb tiny cb cov le_rfl ?_
  have xp:0≤X:=size_nn ..
  have wn:0≤widthBudget M κ K η B c X:=zero_le_one.trans (widthBudget_one ..)
  exact freeze w.cen (mul_nonneg w.cp.le xp) wn rfl
    (le_trans (le_max_right ..) (le_max_right ..)) rb _ ν

theorem to_population {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1):
    ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ (k m p:ℕ) [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
      (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → (∀i j,(∑t,F i t*F j t)=correl P i j) →
    Strip.projectedGap P 1 u ρ → 2*η≤a → a≤1-2*η → k+m≤3*k → k+m≤3*m →
    let n:=k+m
    let R:=logSize n p^3/n
    R≤1 → R≤tolerance (rootCost M κ K η c) η →
    ∃s f, Calibrated n P F M κ K η c a s f ∧
    let r:=stretch κ K η c ^2 * logSize 1 p
    ∃ (rn:0<r) (sz:mass (linearArray n P F s f⁻¹)≤√r),
    |(sample P n).real {x|wildDouble ν .upper x (2*η) a}-a| ≤
      C*R+movedError P F ν n s f r rn sz:=by
  obtain ⟨γ,gp,gap⟩:=cubic_gap hac
  obtain ⟨c,cp,answer⟩:=double_coverage mn kn kp ep eu bt gu gr ru
  let L:=screen B M κ K η c γ
  let U:=coverBase B M κ K η c γ
  obtain ⟨lb,jl⟩:=screen_bounds B M κ K η c γ
  obtain ⟨H,δ,C,hp,_,pc,run⟩:=answer L U lb jl (le_max_left _ _)
  refine ⟨c,C,cp,pc,?_⟩
  intro k m p _ _ _ _ P F a law fac proj lo hi ba bc n R sm tol
  obtain ⟨s,f,w,rp,sz,h⟩:=run k m p P ν F a law wt mm fac proj lo hi ba bc sm tol
  exact ⟨s,f,w,rp,sz,h (batch_verified w mn wt mm bt gp gap hp.le)⟩
#print axioms batch_verified
#print axioms to_population
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
