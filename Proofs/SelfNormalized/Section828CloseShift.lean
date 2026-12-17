import SelfNormalized.Section828CloseBase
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
theorem close_model_of_value (ep:0<η) (eu:η<1/2) (cp:0<c) (kn:0≤K) (hn:0≤H)
    (un:0≤U) (cn:0≤C) (vp:0<V) (tn:0≤T) (hm:momentBound P 6 M)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s) (le:1/(n:ℝ)^2≤(η/2)/(16*p))
    (identity:∀t∈Icc η (1-η),∀x:Rows n p,(∫z,anchored w χ d₀ t z * markJet z x).re=
      commonBias w χ d₀ t x+t-gaussValue w χ d₀ t x)
    (gerr:∀x∉badScatter P n D,∀t∈Icc η (1-η),|gaussValue w χ d₀ t x-t|≤(T+16*p)/(n:ℝ)^2)
    (bd:(sample P n).real {x|¬CoupledDesign w χ (η/2) c K H B U C V T d₀ x}≤L/(n:ℝ)^2)
    (bs:(sample P n).real (badScatter P n D)≤L'/(n:ℝ)^2):
    ∃S:Set (Rows n p),CloseModel P n η (closeA p c K U C V T) (closeF p c K U C V T)
      (closeL p M η c K U C V T L L') (fun t x=>(∫z,anchored w χ d₀ t z * markJet z x).re) S:=by
  obtain ⟨rp,fp,_,_⟩:=close_pos p ep cp kn un cn vp tn
  let bad:={x:Rows n p|¬CoupledDesign w χ (η/2) c K H B U C V T d₀ x}
  let rare:={x:Rows n p|¬sixthWidth x≤closeRadius p η c K U C V T}
  let S:=(bad ∪ badScatter P n D) ∪ rare
  have good {x:Rows n p} (hx:x∉S):CoupledDesign w χ (η/2) c K H B U C V T d₀ x:=
    not_not.mp fun e=>hx (Or.inl (Or.inl e))
  have small {x:Rows n p} (hx:x∉S):sixthWidth x≤closeRadius p η c K U C V T:=
    not_not.mp fun e=>hx (Or.inr e)
  have est {x:Rows n p} (hx:x∉S) (t:ℝ) (ht:t∈Icc η (1-η)):=
    close_cut ep eu cp kn hn un cn vp tn q sym le (good hx) (small hx) ht
  refine ⟨S,?_,?_,?_,?_⟩
  · have v:=sixthWidth_bad (n:=n) P hm rp
    refine (measureReal_union_le ..).trans
      ((add_le_add ((measureReal_union_le ..).trans (add_le_add bd bs)) v).trans ?_)
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (le_abs_self _)) (sq_nonneg _)
  · intro x hx t ht
    have near:=gerr x (fun e=>hx (Or.inl (Or.inr e))) t ht
    have cmp:=(good hx).near t (middle_half ep ht)
    have low:1/(n:ℝ)^2≤sixthWidth x:=le_add_of_nonneg_right (by positivity)
    have pay:(T+16*p)/(n:ℝ)^2≤(T+16*p)*sixthWidth x:=by
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left low (by positivity)
    have fee:=mul_nonneg fp.le (sixthWidth_pos x).le
    rw [identity t ht,closeF,abs_le]
    constructor<;>linarith only [(abs_le.mp near).1,(abs_le.mp near).2,(abs_le.mp cmp).1,
      (abs_le.mp cmp).2,(abs_le.mp (est hx t ht)).1,(abs_le.mp (est hx t ht)).2,pay,fee]
  · intro x hx t ht
    exact close_size ep cp kn vp fp (good hx) (small hx) ht (est hx t ht)
  intro x hx t ht s hs
  have g:=good hx
  have mv:=g.lip.move g.design kn cp vp.le (show |(1:ℝ)|≤5 by norm_num)
    (jet_in_area (half_pos ep) (middle_half ep ht)) (jet_in_area (half_pos ep) (middle_half ep hs))
  rw [show ‖(t,(0:ℝ))-(s,(0:ℝ))‖=|t-s| by simp [Prod.norm_def]] at mv
  change |rankJet w χ x t 1-rankJet w χ x s 1|≤_ at mv
  have a:=(abs_sub_le (displacement t x) (rankJet w χ x t 1) (displacement s x)).trans
    (add_le_add (est hx t ht) ((abs_sub_le _ (rankJet w χ x s 1) _).trans
      (add_le_add mv ((abs_sub_comm _ _).le.trans (est hx s hs)))))
  refine a.trans ?_
  have e:=mul_nonneg (mul_nonneg fp.le (sqrt_nonneg (sixthWidth x))) (abs_nonneg (t-s))
  have k:=mul_nonneg (show 0≤T+16*p by positivity) (sixthWidth_pos x).le
  unfold closeA closeF
  linarith only [e,k]

#print axioms close_model_of_value
end SelfNormalized.TwoRunBounds.Pop
end
