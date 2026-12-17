import SelfNormalized.Section828Increment
import SelfNormalized.Section828SlopeBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
variable {g h:RankPlane p→ℂ}

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {S:Set (Rows n p)} {A J N:ℝ}

def slopeCost (P:RowLaw p) (d V A B J L N:ℝ):ℝ:=
  jointBill P d*weightedCost d (planeDegree p) V^2+(2*N*A+B*(J+1)*L)

/-- Signed estimate for an interval of rank levels of length at most n⁻¹. -/
theorem signed_slope (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (vn:0≤V)
    (sym:∀s,w (-s)=w s) (lip:JetLip w χ η (doubleRate b ρ) V d₀)
    (ha:a∈Icc η (1-η)) (hs:s∈Icc η (1-η)) (ht:t∈Icc η (1-η))
    (bn:0≤B) (jn:0≤J) (nn:0≤N)
    (fi:Integrable (globalMark w χ d₀ a) (sample P n))
    (fb:∀x,|globalMark w χ d₀ a x|≤B)
    (fm:(∫x,|globalMark w χ d₀ a x| ∂sample P n)≤A/n)
    (rare:(sample P n).real S≤L/(n:ℝ)^2)
    (gs:∀x∉S,|gaussValue w χ d₀ s x-s|≤N/(n:ℝ)^2)
    (gt:∀x∉S,|gaussValue w χ d₀ t x-t|≤N/(n:ℝ)^2)
    (glip:∀x,|gaussValue w χ d₀ s x-gaussValue w χ d₀ t x|≤J*|s-t|)
    (gi:Integrable (gaussValue w χ d₀ s) (sample P n))
    (gj:Integrable (gaussValue w χ d₀ t) (sample P n)) (st:|s-t|≤1/(n:ℝ)):
    let f:=fun x=>globalMark w χ d₀ a x*
      ((faceTrial w χ d₀ s x-faceTrial w χ d₀ t x)-(s-t))
    Integrable f (sample P n) ∧ |∫x,f x ∂sample P n|≤
      slopeCost P (doubleRate b ρ) V A B J L N/(n:ℝ)^3:=by
  have dn:0≤jointBill P (doubleRate b ρ):=by unfold jointBill;positivity
  exact slope_combine (j₁:=faceTrial w χ d₀ s) (j₂:=faceTrial w χ d₀ t)
    (W:=weightedCost (doubleRate b ρ) (planeDegree p) V)
    bn jn nn dn fi fb fm rare gs gt glip gi gj st
    (joint_increment std hm gap bp ru ep vn sym lip ha hs ht)

/-- At step n⁻¹, the centered finite difference has a signed
second-order bound against the correction. -/
theorem scaled_slope (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (vn:0≤V)
    (sym:∀s,w (-s)=w s) (lip:JetLip w χ η (doubleRate b ρ) V d₀)
    (ha:a∈Icc η (1-η)) (hs:t+1/(n:ℝ)∈Icc η (1-η)) (ht:t∈Icc η (1-η))
    (bn:0≤B) (jn:0≤J) (nn:0≤N)
    (fi:Integrable (globalMark w χ d₀ a) (sample P n))
    (fb:∀x,|globalMark w χ d₀ a x|≤B)
    (fm:(∫x,|globalMark w χ d₀ a x| ∂sample P n)≤A/n)
    (rare:(sample P n).real S≤L/(n:ℝ)^2)
    (gs:∀x∉S,|gaussValue w χ d₀ (t+1/(n:ℝ)) x-(t+1/(n:ℝ))|≤N/(n:ℝ)^2)
    (gt:∀x∉S,|gaussValue w χ d₀ t x-t|≤N/(n:ℝ)^2)
    (glip:∀x,|gaussValue w χ d₀ (t+1/(n:ℝ)) x-gaussValue w χ d₀ t x|≤J*|(t+1/(n:ℝ))-t|)
    (gi:Integrable (gaussValue w χ d₀ (t+1/(n:ℝ))) (sample P n))
    (gj:Integrable (gaussValue w χ d₀ t) (sample P n)):
    let f:=fun x=>globalMark w χ d₀ a x*
      ((n:ℝ)*(faceTrial w χ d₀ (t+1/(n:ℝ)) x-faceTrial w χ d₀ t x)-1)
    Integrable f (sample P n) ∧ |∫x,f x ∂sample P n|≤
      slopeCost P (doubleRate b ρ) V A B J L N/(n:ℝ)^2:=by
  have st:|t+1/(n:ℝ)-t|≤1/(n:ℝ):=by
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact slope_scale (f:=globalMark w χ d₀ a) (j₁:=faceTrial w χ d₀ (t+1/(n:ℝ)))
    (j₂:=faceTrial w χ d₀ t) (t:=t) (n:=n)
    (signed_slope std hm gap bp ru ep vn sym lip ha hs ht bn jn nn fi fb fm rare gs gt glip gi gj st)

#print axioms signed_slope
#print axioms scaled_slope
end SelfNormalized.TwoRunBounds.Pop
end
