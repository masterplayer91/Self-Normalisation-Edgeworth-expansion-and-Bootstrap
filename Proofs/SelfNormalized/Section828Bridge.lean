import SelfNormalized.Section828GaussBase
import SelfNormalized.Section828Face
import SelfNormalized.Section828Compare
import SelfNormalized.Section828Real
import SelfNormalized.Section828GlobalBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {g:RankPlane p→ℂ} {f:Rows n p→ℝ}

def planeDegree (p:ℕ):ℕ:=4*firstOrder p (scatterOrder p+1)

def rankPrice (P:RowLaw p) (d B V L T:ℝ):ℝ :=
  jointBill P d * weightedCost d (planeDegree p) V ^ 2 + B*(L+T)

theorem contrast (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (bn:0≤B) (vn:0≤V) (rn:0≤r)
    (wg:spectralWeight volume (doubleRate b ρ) (planeDegree p) n (V*r) g)
    (wh:spectralWeight volume (doubleRate b ρ) (planeDegree p) n V (anchored w χ d₀ a))
    (fm:Measurable f) (fb:∀x,|f x|≤B*r) (eq:∀x,f x=(∫z,g z*markJet z x).re)
    (resp:∀x,(∫z,anchored w χ d₀ a z * evenDiff z x).re =
      faceTrial w χ d₀ a x-gaussValue w χ d₀ a x)
    (fi:Integrable (faceTrial w χ d₀ a) (sample P n))
    (gi:Integrable (gaussValue w χ d₀ a) (sample P n))
    (face:(∫x,|({y:Rows n p|rawRank y≤a}:Set _).indicator (fun _=>(1:ℝ)) x-faceTrial w χ d₀ a x|
      ∂sample P n)≤L/(n:ℝ)^2)
    (plain:(∫x,|gaussValue w χ d₀ a x-a| ∂sample P n)≤T/(n:ℝ)^2):
    |∫x,f x*((if rawRank x≤a then (1:ℝ) else 0)-a) ∂sample P n|≤
      rankPrice P (doubleRate b ρ) B V L T/(n:ℝ)^2*r:=by
  let Q:=sample P n
  let i:=fun x:Rows n p=>if rawRank x≤a then (1:ℝ) else 0
  have ix:i=({y:Rows n p|rawRank y≤a}:Set _).indicator (fun _=>(1:ℝ)):=by
    funext x;by_cases q:rawRank x≤a <;> simp [i,Set.indicator,q]
  have ii:Integrable i Q:=by
    rw [ix]
    exact (integrable_const _).indicator (measurableSet_le raw_rank_measurable measurable_const)
  have e:=(joint_real std hm gap bp ru (mul_nonneg vn rn) vn wg wh).2
  dsimp only at e
  simp_rw [resp,←eq] at e
  rw [←ix] at face
  refine (rank_replace fm fb (mul_nonneg bn rn) ii fi gi face plain e).trans_eq ?_
  unfold rankPrice weightedCost
  ring

theorem anchor_diff (ep:0<η) (lip:JetLip w χ η c V d₀)
    (ht:t∈Icc η (1-η)) (hs:s∈Icc η (1-η)):
    spectralWeight volume c (planeDegree p) n (V*|t-s|)
      (fun z=>anchored w χ d₀ t z-anchored w χ d₀ s z):=by
  have e:=translation (center d₀) (lip.2 _ (jet_in_area ep ht) _ (jet_in_area ep hs))
  rw [show ‖(t,(0:ℝ))-(s,(0:ℝ))‖=|t-s| by simp [Prod.norm_def]] at e
  simp only [anchored,translate,←sub_mul]
  exact e

end SelfNormalized.TwoRunBounds.Pop
end
