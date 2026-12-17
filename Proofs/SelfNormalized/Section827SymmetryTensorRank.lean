import SelfNormalized.Section827SymmetryTensorDesign
import SelfNormalized.Section827SymmetryContract
import SelfNormalized.Section827RankJet
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

def tensorRank (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (x:Rows n p) (t:ℝ):ℝ:=
  (∫ s,tensorBand 4 (boxProfile w χ (chartWidth x t)) x s).re

def tensorCost (p:ℕ) (c V:ℝ):ℝ:=128*(V*(expCost c (4*firstOrder p (scatterOrder p+1))+1))

theorem tensorCost_pos (p:ℕ) (cp:0<c) (vp:0<V):0<tensorCost p c V:=by
  have e:=expCost_pos cp (4*firstOrder p (scatterOrder p+1))
  unfold tensorCost
  positivity

theorem tensor_rank_le [NeZero n]
    (design:EvenDesign w χ η c K H B U C x)
    (lip:JetLip w χ η c V x) (ep:0<η) (cp:0<c) (kn:0≤K) (vn:0≤V)
    {t:ℝ} (ht:t∈Icc η (1-η)) (hf:SmoothBand 4 (scatterOrder p) n H
       (boxProfile w χ (chartWidth x t))):
    Integrable (tensorBand 4 (boxProfile w χ (chartWidth x t)) x) volume ∧
    |rankJet w χ x t 1-tensorRank w χ x t/(n:ℝ)|≤tensorCost p c V*sixthWidth x:=by
  have wt:=lip.1 _ (jet_in_area ep ht)
  have e:jetBand w χ x (t,0) = scatterWeight 4 n (boxProfile w χ (chartWidth x t)):=by
    simp [jetBand]
  rw [e] at wt
  obtain ⟨i,l⟩:=jet_tensor_bound kn design.size design.damp cp vn hf wt
  refine ⟨i,?_⟩
  rw [rankJet,e,tensorRank]
  exact l.trans_eq (by unfold tensorCost;ring)

structure TensorRankEvent (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (η A E F R:ℝ)
    (x:Rows n p):Prop where
  jet:RankJetEvent w χ η A E F x
  coefficient:∀t∈Icc (η/2) (1-η/2),
    Integrable (tensorBand 4 (boxProfile w χ (chartWidth x t)) x) volume ∧
    |rankJet w χ x t 1-tensorRank w χ x t/(n:ℝ)|≤R*sixthWidth x
  cutoff:∀a∈Icc η (1-η),
    |(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3
      -(a-tensorRank w χ x a/(n:ℝ))|≤(F+R)*sixthWidth x

#print axioms tensor_rank_le

end SelfNormalized.TwoRunBounds
end
