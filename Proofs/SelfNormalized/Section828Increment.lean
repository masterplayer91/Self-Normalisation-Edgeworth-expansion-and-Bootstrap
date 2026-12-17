import SelfNormalized.Section828Rank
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


theorem response_integrable (wh:spectralWeight volume c k n V h) (x:Rows n p):
    Integrable (fun u=>h u*evenDiff u x) volume:=by
  have vm:Continuous (fun u=>rawOsc (flipNum u) x):=by
    unfold rawOsc planePair flipNum
    fun_prop
  have i:=response_weight_aux (v:=fun u=>rawOsc (flipNum u) x)
    wh.1 (weight_int wh) vm.measurable (fun u=>(Complex.norm_exp_ofReal_mul_I _).le)
  simp only [evenDiff,mul_sub,←mul_div_assoc,mul_add]
  exact (((response_raw wh x).add i).div_const _).sub (response_gauss wh x)

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

theorem increment_response (ep:0<η) (lip:JetLip w χ η c V d₀)
    (sym:∀s,w (-s)=w s) (hs:s∈Icc η (1-η)) (ht:t∈Icc η (1-η)) (x:Rows n p):
    (∫u,(anchored w χ d₀ s u-anchored w χ d₀ t u)*evenDiff u x).re=
      (faceTrial w χ d₀ s x-faceTrial w χ d₀ t x)-(gaussValue w χ d₀ s x-gaussValue w χ d₀ t x):=by
  have i(v:ℝ)(hv:v∈Icc η (1-η)):
      Integrable (fun u=>anchored w χ d₀ v u*evenDiff u x) volume:=
    response_integrable (translation (center d₀) (lip.1 _ (jet_in_area ep hv))) x
  simp only [sub_mul]
  rw [integral_sub (i s hs) (i t ht),Complex.sub_re,anchor_response ep lip sym hs,
    anchor_response ep lip sym ht]
  ring

/-- A change of rank cut is tested directly with the difference of its
two frequency weights. This preserves the length factor in the error. -/
theorem joint_increment (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (vn:0≤V)
    (sym:∀s,w (-s)=w s) (lip:JetLip w χ η (doubleRate b ρ) V d₀)
    (ha:a∈Icc η (1-η)) (hs:s∈Icc η (1-η)) (ht:t∈Icc η (1-η)):
    let d:=doubleRate b ρ
    let f:=fun x:Rows n p=>globalMark w χ d₀ a x*
      ((faceTrial w χ d₀ s x-faceTrial w χ d₀ t x)-
       (gaussValue w χ d₀ s x-gaussValue w χ d₀ t x))
    Integrable f (sample P n) ∧ |∫x,f x ∂sample P n|≤
      jointBill P d/(n:ℝ)^2*weightedCost d (planeDegree p) V ^2 * |s-t|:=by
  have wg:spectralWeight volume (doubleRate b ρ) (planeDegree p) n V
      (anchored w χ d₀ a):=translation (center d₀) (lip.1 _ (jet_in_area ep ha))
  have j:=joint_real std hm gap bp ru vn (mul_nonneg vn (abs_nonneg _))
    wg (anchor_diff ep lip hs ht)
  dsimp only at j
  simp_rw [increment_response ep lip sym hs ht] at j
  refine ⟨j.1,j.2.trans_eq ?_⟩
  unfold weightedCost
  ring

#print axioms joint_increment
end SelfNormalized.TwoRunBounds.Pop
end
