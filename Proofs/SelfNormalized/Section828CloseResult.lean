import SelfNormalized.Section828CloseShift
import SelfNormalized.Section828GaussMark
import SelfNormalized.Section828GaussUnit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀ x:Rows n p}
    {η K H H₀ B C V T D L L':ℝ} {J:NumSpace p→ℝ}

variable [NeZero p] [NeZero n]

/-- The same regular set controls all levels, both fitted quantiles
and the random displacement. The correction is the integral of the
two polynomial layers against a fixed deterministic chart. -/
theorem close_model (ep:0<η) (eu:η<1/2) (cp:0<c) (kn:0≤K) (hn:0≤H)
    (un:0≤U) (cn:0≤C) (vp:0<V) (tn:0≤T) (hm:momentBound P 6 M)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s) (le:1/(n:ℝ)^2≤(η/2)/(16*p))
    (hn₀:0≤H₀) (smooth:∀t∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H₀
      (boxProfile w χ (chartWidth d₀ t)))
    (gerr:∀x∉badScatter P n D,∀t∈Icc η (1-η),|gaussValue w χ d₀ t x-t|≤(T+16*p)/(n:ℝ)^2)
    (bd:(sample P n).real {x|¬CoupledDesign w χ (η/2) c K H B U C V T d₀ x}≤L/(n:ℝ)^2)
    (bs:(sample P n).real (badScatter P n D)≤L'/(n:ℝ)^2):
    ∃S:Set (Rows n p),CloseModel P n η (closeA p c K U C V T) (closeF p c K U C V T)
      (closeL p M η c K U C V T L L') (fun t x=>(∫z,anchored w χ d₀ t z * markJet z x).re) S:=by
  exact close_model_of_value ep eu cp kn hn un cn vp tn hm q sym le
    (fun t ht x=>anchored_mark hn₀ (smooth t ht) x) gerr bd bs

#print axioms close_model
end SelfNormalized.TwoRunBounds.Pop
end
