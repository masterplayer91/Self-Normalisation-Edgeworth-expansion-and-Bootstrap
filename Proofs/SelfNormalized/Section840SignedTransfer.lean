import SelfNormalized.Section839LocalTangent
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

open Response (stretch)
open Base
set_option maxHeartbeats 7500000

/-- The calibration constant is selected before invoking the local law,
    while the local thresholds and error constants are selected before
    seeing any data class, dimension, sample size or level. -/
theorem double_wild_ready {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1)
    (localTest:∀ c:ℝ,0<c → ∃ z r A δ:ℝ, 0≤z ∧ 0<r ∧ 0≤A ∧ 0<δ ∧
      ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
      Strip.projectedGap P (order n) u ρ → hdRate n p<δ → PopulationTest P F n ν M κ K η c a r z A) :
    ∃ C:ℝ,0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → (∀i j,(∑t,F i t*F j t)=correl P i j) →
    Strip.projectedGap P (order n) u ρ → 2*η≤a → a≤1-2*η →
    target ν P n η a≤C*hdRate n p:=by
  obtain ⟨c,C,cp,co,base⟩:=to_population mn kn kp ep eu bt gu gr ru hac wt mm
  obtain ⟨z,r,A,δ,zp,rp,an,dp,test⟩:=localTest c cp
  let δ₁:=min (cutoffRate M κ K η c) δ
  have d:0<δ₁:=lt_min (cutoff_pos ep ..) dp
  let V:=remainderCost M κ K η c B z A r u ρ
  have en:0≤V:=by unfold V remainderCost;positivity
  refine ⟨max (C+V) δ₁⁻¹,
    lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro n p _ _ P F a law fac gap lo hi
  apply uniformize d ep _ n p P ν lo hi
  intro sm
  have sm₁:=sm.trans_le (min_le_left ..)
  have one:=sm₁.trans_le (min_le_left ..)
  have sm₂:=sm₁.le.trans (min_le_right ..)
  obtain ⟨i,j,e,ip,jp,ba,bc⟩:=balanced one
  subst n
  letI:NeZero i:=⟨ip.ne'⟩
  letI:NeZero j:=⟨jp.ne'⟩
  have gap₁:=singleton_gap (i+j) gap
  obtain ⟨s,f,w,lp,sz,ans⟩:=base i j p P F a law fac gap₁ lo hi ba bc one.le sm₂
  have bnd:=tangent_bound w mn wt one.le zp an rp ba bc gap₁ gu gr ru
    (test (i+j) p P F a gap (sm.trans_le (min_le_right ..))) lp sz
  rw [add_mul]
  exact ans.trans (add_le_add le_rfl bnd)

#print axioms double_wild_ready
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
