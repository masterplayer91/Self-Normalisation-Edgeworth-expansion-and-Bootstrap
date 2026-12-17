import SelfNormalized.Section839Quantified
import SelfNormalized.Section839IntPopTangent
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
/-- Single population estimate at an arbitrary calibrated point.
The shifted tangent event uses the original iid rows, and all coordinates
in the intersection must pass their own row tests. -/
def PopulationTest (P:ProbabilityMeasure (Vec p)) [NeZero p] (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (ν:ProbabilityMeasure ℝ) (M κ K η c a r z A:ℝ):Prop:=
  ∀s f, Calibrated n P F M κ K η c a s f →
    let l:=stretch κ K η c^2*logSize 1 p
    ∀ (lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l),
    let W:=fittedWeights n P F s f⁻¹ l lp sz
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    let X:=Strip.tangentRetained (n:=n) (Strip.scaled n g Y) r s
    ∀J:Finset (Fin p), J.Nonempty → J.card≤lastIndex (rate n p) →
      |(sample P n).real {x|J⊆X x} -
        (upperIntersection F J s + movedCorrection n P F s g Y J)|≤
        A*hdRate n p*cover (padded F s) z J

def remainderCost (M κ K η c B z A r u ρ:ℝ):=
  |Response.tangentCost M κ K η c B z A r u ρ|+|Response.covCost M κ K η c B|

theorem tangent_bound [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p] {u ρ:ℝ}
    (w:Calibrated (k+m) P F M κ K η c a s f) (mn:0≤M) (wt:boundedWeights ν B)
    (small:hdRate (k+m) p ≤ 1) (zp:0≤z) (ap:0≤A) (rp:0<r)
    (ba:k+m≤3*k) (bc:k+m≤3*m) (gap:Strip.projectedGap P 1 u ρ) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (test:PopulationTest P F (k+m) ν M κ K η c a r z A):
    let l:=stretch κ K η c^2*logSize 1 p
    ∀(lp:0<l) (sz:mass (linearArray (k+m) P F s f⁻¹)≤√l),
    movedError P F ν (k+m) s f l lp sz ≤ remainderCost M κ K η c B z A r u ρ *hdRate (k+m) p:=by
  intro l lp sz
  let n:=k+m
  let W:=fittedWeights n P F s f⁻¹ l lp sz
  let g:=responseScale n P F s l*l/f
  let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
  let R:=hdRate n p
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have rn:0≤R:=by unfold R hdRate;positivity
  have fe:=w.population_tangent mn wt lp sz small zp ap rp ba bc gap gu gr ru (test s f w lp sz)
  have h:=w.moved_anchor mn wt lp sz
  have d₀:logSize n p^2/n≤R:=div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (logSize_ge_one n p) (by decide)) (Nat.cast_nonneg _)
  have mv:=h.trans (mul_le_mul (le_abs_self _) d₀ (by positivity) (abs_nonneg _))
  change |(sample P n).real {x:Rows n p|maximum .upper x+g*empirical Y x≤s}-
    movedLevel n P F s g Y|≤remainderCost M κ K η c B z A r u ρ * R
  refine (abs_sub_le _ a _).trans ?_
  rw [abs_sub_comm a,remainderCost,add_mul]
  exact add_le_add (fe.trans (mul_le_mul_of_nonneg_right (le_abs_self _) rn)) mv

/-- Full-range transfer. The final implication states the one local
comparison still required. Only small rates use that comparison. -/
theorem double_wild_from_tangent {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1)
    (zp:0≤z) (rp:0<r) (an:0≤A) {δ:ℝ} (dp:0<δ):
    ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → (∀i j,(∑t,F i t*F j t)=correl P i j) →
    Strip.projectedGap P (order n) u ρ → 2*η≤a → a≤1-2*η →
    (hdRate n p<δ → PopulationTest P F n ν M κ K η c a r z A) →
    target ν P n η a≤C*hdRate n p:=by
  obtain ⟨c,C,cp,co,base⟩:=to_population mn kn kp ep eu bt gu gr ru hac wt mm
  let δ₁:=min (cutoffRate M κ K η c) δ
  have d:0<δ₁:=lt_min (cutoff_pos ep ..) dp
  let V:=remainderCost M κ K η c B z A r u ρ
  have en:0≤V:=by unfold V remainderCost;positivity
  refine ⟨c,max (C+V) δ₁⁻¹,cp,
    lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro n p _ _ P F a law fac gap lo hi h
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
    (h (sm.trans_le (min_le_right ..))) lp sz
  rw [add_mul]
  exact ans.trans (add_le_add le_rfl bnd)

#print axioms double_wild_from_tangent
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
