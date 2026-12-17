import SelfNormalized.Section839Balance
import SelfNormalized.Section839Dispatch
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
def order (n:ℕ):ℕ:=⌈5*(1+log (n:ℝ))⌉₊

theorem singleton_gap {u ρ:ℝ} (n:ℕ) (h:Strip.projectedGap P (order n) u ρ):
    Strip.projectedGap P 1 u ρ:=by
  have one:1≤order n:=Nat.ceil_pos.mpr (by have:=log_natCast_nonneg n;positivity)
  intro J nj jc
  exact h J nj (jc.trans one)

theorem quantified {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1)
    (zp:0<z) (rp:0<r):
    ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → (∀i j,(∑t,F i t*F j t)=correl P i j) →
    Strip.projectedGap P 1 u ρ → 2*η≤a → a≤1-2*η →
    let R:=hdRate n p
    R<cutoffRate M κ K η c →
    ∃s f, Calibrated n P F M κ K η c a s f ∧
    let l:=stretch κ K η c^2*logSize 1 p
    ∃ (lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l),
    target ν P n η a ≤ C*R+errorCost K η z * populationResidual n P F ν s f l r z lp sz:=by
  obtain ⟨c,C,cp,cpos,h⟩:=to_population mn kn kp ep eu bt gu gr ru hac wt mm
  have cn:0≤cost M κ K η c B z r:=by unfold cost;positivity
  refine ⟨c,C+cost M κ K η c B z r,cp,by positivity,?_⟩
  intro n p _ _ P F a law fac gap lo hi R sm
  have sm₁:=lt_of_lt_of_le sm (min_le_left _ _)
  have sm₂:=sm.le.trans (min_le_right _ _)
  obtain ⟨i,j,e,ip,jp,ba,bc⟩:=balanced sm₁
  subst n
  letI:NeZero i:=⟨ip.ne'⟩
  letI:NeZero j:=⟨jp.ne'⟩
  obtain ⟨s,f,w,lp,sz,ans⟩:=h i j p P F a law fac gap lo hi ba bc sm₁.le sm₂
  refine ⟨s,f,w,lp,sz,ans.trans ?_⟩
  rw [add_mul,add_assoc]
  exact add_le_add le_rfl (balance w mn wt sm₁.le zp rp lp sz)

def LocalLaw (P:ProbabilityMeasure (Vec p)) [NeZero p] (F:Matrix (Fin p) (Fin p) ℝ)
    (n:ℕ) (ν:ProbabilityMeasure ℝ) (M κ K η c a r z A:ℝ):Prop:=
  ∀s f, Calibrated n P F M κ K η c a s f →
    let l:=stretch κ K η c^2*logSize 1 p
    ∀ (lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l),
    populationResidual n P F ν s f l r z lp sz≤A*hdRate n p

theorem full_range_transfer {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1)
    (zp:0<z) (rp:0<r) (A:ℝ) (an:0≤A) {δ:ℝ} (dp:0<δ):
    ∃ c C:ℝ,0<c ∧ 0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → (∀i j,(∑t,F i t*F j t)=correl P i j) →
    Strip.projectedGap P (order n) u ρ → 2*η≤a → a≤1-2*η →
    (hdRate n p<δ → LocalLaw P F n ν M κ K η c a r z A) →
    target ν P n η a≤C*hdRate n p:=by
  obtain ⟨c,C,cp,co,base⟩:=quantified mn kn kp ep eu bt gu gr ru hac wt mm zp rp
  let δ₁:=min (cutoffRate M κ K η c) δ
  have d:0<δ₁:=lt_min (cutoff_pos ep ..) dp
  have en:0≤errorCost K η z:=by unfold errorCost genBudget;positivity
  refine ⟨c,max (C+errorCost K η z*A) δ₁⁻¹,cp,
    lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro n p _ _ P F a law fac gap lo hi h
  apply uniformize d ep _ n p P ν lo hi
  intro sm
  obtain ⟨s,f,w,lp,sz,ans⟩:=base n p P F a law fac (singleton_gap n gap) lo hi
    (sm.trans_le (min_le_left ..))
  have err:=h (sm.trans_le (min_le_right ..)) s f w lp sz
  rw [add_mul,mul_assoc]
  exact ans.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err en))

#print axioms quantified
#print axioms full_range_transfer
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
