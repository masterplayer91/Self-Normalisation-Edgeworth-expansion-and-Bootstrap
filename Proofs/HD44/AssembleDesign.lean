import HD44.TrialFromLow
import HD44.GJetRelative
import HD44.ObsPolyPaths
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Correction


open Wild45 (W₁ W₂)
open HD44.Six.Uniform.Cubic (UniformFitReduction)
variable {ω : Weights p C} {S V D R₀ c₀ τ j₀ L₀ : ℝ}

structure FaceBudget (η T K M D A B H : ℝ) : Prop where
  dn : 0 ≤ D
  da : D ≤ A
  h1 : 1 ≤ H
  h4 : ∀ r : ℝ, r = 1 ∨ r = Wild45.raw W₁ 4 ∨ r = Wild45.raw W₂ 4 →
    |r| * (Tilt.Jet.factor η T K D 4 * 2 / 24) + Tilt.Jet.factor η T K D 4 * 2 / 8 ≤ H
  h6 : Tilt.Jet.factor η T K D 6 * 2 / 144 / 2 ≤ H
  hp : (1+M) * (4*(Tilt.Jet.factor η T K D 4/24) + 6*(Tilt.Jet.factor η T K D 6/144)) ≤ H
  fit : 2*amplitude M * (H*D) ≤ A/2
  pop : H*D ≤ B/2

namespace TrialPoly
def TrialData (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (ω : Weights p C) (q α t A M S T κ s η R₀ j₀ L₀ c₀ : ℝ) : Prop :=
  (∀ j, ∀ k : ℕ,1 ≤ k → k ≤ 3 →
      √(Dsize n p) * horizontalBudget Y q t η T j 0 k ≤ R₀) ∧
  (∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ∀ l : Fin p,∀ a : ℝ,∀ ha : 0 ≤ a,
      a * (ω.w l + if l=j then 1 else 0) ≤ 1 →
      q * budgetAt Y q t η T j (v • direction Y ξ) 4 (marking covar l a)
        (marking_nn covar l ha) ≤ S) ∧
  Comparison ν Y F ω q α t A M S T κ s j₀ L₀ c₀
end TrialPoly

def DesignData (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ η D R₀ j₀ L₀ c₀ : ℝ) : Prop :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    (Tilt.Jet.Relative n (trim Y) q a (mu n p) (Tilt.Jet.lane4 p) D ∧
      Tilt.Jet.Relative n (trim Y) q a (mu n p) (Tilt.Jet.lane22 p) D ∧
      Tilt.Jet.Relative n (trim Y) q a (mu n p) (Tilt.Jet.lane6 p) D) ∧
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      (padded η (a-c-L*V+d+z) →
        TrialPoly.TrialData ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1 η R₀ j₀ L₀ c₀) ∧
      (padded η (a-c+L*V-d-z) →
        TrialPoly.TrialData ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1) η R₀ j₀ L₀ c₀)

theorem concrete_design
    (red : UniformFitReduction M κ K R₀ T L₀ c₀ (TrialPoly.levelFloor T/4) j₀ τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K)
    (cst : Constants η J 1 L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 1 ≤ A) (dn : 1 ≤ D) (fb : 1 ≤ D*fittedBase M T κ)
    (costs : FaceBudget η T K M (6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ))) A B H)
    (sn : 0 ≤ S) (ds : δ ≤ TrialPoly.shiftLimit T (trialCost S M))
    (we : ω.w = invoice F q A) (jl : 2*C+1 ≤ J) (fl : fee M K T κ ≤ L)
    (data : DesignData P n F ω q a M K T κ A S J L δ η D R₀ j₀ L₀ c₀) :
    DesignKernels P n F ω q a M K T κ A S J L δ := by
  have cost : ∀ j, expenses F q A j ≤ ω.w j := by
    intro j
    rw [we, invoice]
    linarith [(uniformWeights p).nn j]
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2,cst.eta]
  intro Y ok
  obtain ⟨d₄,d₂₂,d₆⟩ := (data Y ok).1
  have words : Tilt.Jet.WordFit Y q a F (D*fittedBase M T κ) :=
    ⟨Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₄,
     Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₂₂,
     Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₆⟩
  have hw := Tilt.Jet.invoice_incidence costs.dn ap costs.da we
  have bound := fun r hx => Tilt.Jet.fit_faces_bound mn cst.eta kp ku law fac loc lo rs ok.1 pa
    costs.dn hw (Tilt.Jet.word_fit (zero_le_one.trans fb) words) costs.h1 (costs.h4 r hx) costs.h6 costs.fit
  refine ⟨bound 1 (Or.inl rfl),?_⟩
  intro ν hv
  obtain ⟨cmp₁,cmp₂⟩ := (data Y ok).2 ν hv
  have hsize := bound (Wild45.raw ν 4) (Or.inr (hv.imp
    (fun h => congrArg (fun μ => Wild45.raw μ 4) h) (fun h => congrArg (fun μ => Wild45.raw μ 4) h)))
  let V := budget n 0 ω Y
  have cs : |coeffAt ν (jetH q a) (jetG q a) Y| ≤ J*√V := by
    rw [←fitJet_law]
    exact (local_size_fitted ap cost (fitJet_empty _ _ _ _) (hsize.size ap)).trans
      (mul_le_mul_of_nonneg_right jl (sqrt_nonneg _))
  have vp : 0 < V := budget_pos le_rfl _ _
  have fp := fee_nn (M:=M) (K:=K) (T:=T) kp
  have zle := mul_le_mul_of_nonneg_left (rate_le Y ω) fp
  have zu : fee M K T κ*goalRate n p ≤ L*V :=
    zle.trans (mul_le_mul_of_nonneg_right fl vp.le)
  have su : HD44.Six.scale J 1*V + fee M K T κ*goalRate n p ≤ shifts M K T κ J 1*V := by
    rw [shifts,add_mul];exact add_le_add le_rfl zle
  obtain ⟨p₁,p₂,_,_⟩ := fit_width cst ac vp ok.2.2 cs rfl (shift_positive cst.jp _ _ _)
    (mul_nonneg fp goal_pos.le) zu su
  have reg := reg_of_limit mn cst.eta law.std rl ok.1

  obtain ⟨c₁,b₁,g₁⟩ := cmp₁ p₁
  obtain ⟨c₂,b₂,g₂⟩ := cmp₂ p₂
  exact ⟨hsize,
    TrialPoly.trial_from_low red rate mn cst.eta kp ku sn law loc lo rs ap we ok ds p₁
      (by norm_num) hv c₁ reg b₁ g₁,
    TrialPoly.trial_from_low red rate mn cst.eta kp ku sn law loc lo rs ap we ok ds p₂
      (by norm_num) hv c₂ reg b₂ g₂⟩

end SparseRank
end Counts
end HD44.Six
