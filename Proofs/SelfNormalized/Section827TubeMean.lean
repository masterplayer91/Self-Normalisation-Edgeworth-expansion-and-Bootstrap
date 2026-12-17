import SelfNormalized.Section827TubeTrial
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


open SelfNormalized.Specification (correl spectralBounds)
variable [NeZero p] [NeZero n] {T D C H B η V κ:ℝ} {k:ℕ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {g f:RankPlane p→ℂ}


def MarkPrice (P:RowLaw p) (n:ℕ) (c B:ℝ):Prop:=
  ∀z,‖markedCF P n z‖≤B/(n:ℝ)^2*exp (-c*min (n:ℝ) (firstEnergy z))

theorem mark_int (price:MarkPrice P n c B) (ap:0<c) (bn:0≤B) (un:0≤U)
    (wt:spectralWeight volume c m n U g) (y:RankPlane p):
    Integrable (fun z=>translate y g z*markedCF P n z) ∧
    (∫z,‖translate y g z*markedCF P n z‖)≤B/(n:ℝ)^2*(U*(expCost c m+1)):=by
  refine comb_integral ap un (by positivity) (translation y wt) (marked_meas P n) ?_
  intro z
  exact (price z).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (freqAmp_ge _))) (exp_pos _).le)

def jetMean (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (d₀:Rows n p) (u:ℝ×ℝ):ℝ:=
    (∫z,translate (center d₀) (jetBand w χ d₀ u) z*markedCF P n z).re

def jetBudget (p:ℕ) (c B V:ℝ):=B*(V*(expCost c (4*firstOrder p (scatterOrder p+1))+1))

theorem jet_mean_move (price:MarkPrice P n c B) (ap:0<c) (bn:0≤B) (vp:0<V)
    (lip:JetLip w χ η c V d₀) {u v:ℝ×ℝ} (hu:u∈jetArea p η) (hv:v∈jetArea p η):
    |jetMean P w χ d₀ u-jetMean P w χ d₀ v|≤jetBudget p c B V/(n:ℝ)^2*‖u-v‖:=by
  have i:=fun u hu=>(mark_int price ap bn vp.le (lip.1 u hu) (center d₀)).1
  have h:=(mark_int price ap bn (by positivity) (lip.2 u hu v hv) (center d₀)).2
  unfold jetMean
  rw [←Complex.sub_re,←integral_sub (i u hu) (i v hv)]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [translate,sub_mul] at h ⊢
  exact h.trans_eq (by unfold jetBudget;ring)

theorem tube_int {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {lo hi W:X→ℝ} {E:Set X} {δ y z:ℝ} (wm:Integrable W Q) (wp:∀x,0≤W x)
    (wi:(∫x,W x ∂Q)≤z) (em:MeasurableSet E)
    (li:Integrable (fun x=>W x*lo x) Q) (ui:Integrable (fun x=>W x*hi x) Q)
    (ds:0≤δ)
    (gap:|(∫x,W x*hi x ∂Q)-(∫x,W x*lo x ∂Q)|≤y)
    (pt:∀x,E.indicator (fun _=>1: X→ℝ) x≤hi x-lo x+δ):
    (∫x in E,W x ∂Q)≤y+δ*z:=by
  rw [←integral_indicator em]
  have i:Integrable (fun x=>W x*hi x-W x*lo x) Q:=ui.sub li
  have j:Integrable (fun x=>δ*W x) Q:=wm.const_mul _
  have v:(∫x,E.indicator W x ∂Q)≤∫x,(W x*hi x-W x*lo x)+δ*W x ∂Q:=by
    refine integral_mono (wm.indicator em) (i.add j) ?_
    intro x
    change _≤W x*hi x-W x*lo x+δ*W x
    have h:=mul_le_mul_of_nonneg_left (pt x) (wp x)
    by_cases m:x∈E
    · rw [indicator_of_mem m] at h ⊢
      linarith only [h]
    rw [indicator_of_not_mem m] at h ⊢
    linarith only [h]
  rw [integral_add i j,integral_sub ui li,integral_const_mul] at v
  exact v.trans (add_le_add (abs_le.mp gap).2 (mul_le_mul_of_nonneg_left wi ds))

#print axioms jet_mean_move

end SelfNormalized.TwoRunBounds.Pop
end
