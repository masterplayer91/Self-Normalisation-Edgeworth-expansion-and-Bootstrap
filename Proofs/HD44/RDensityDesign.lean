import HD44.RDensityMatch
import HD44.RDensityLocalFit
import HD44.MinorTarget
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


open Osc.Cubic.Observed
variable {U : ℝ}
def SpatialTests (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ η j₀ L₀ G c₀ : ℝ) : Prop :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      (padded η (a-c-L*V+d+z) →
        Tiles.SpatialTrial ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1 j₀ L₀ G c₀) ∧
      (padded η (a-c+L*V-d-z) →
        Tiles.SpatialTrial ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1) j₀ L₀ G c₀)

/-- The probability comparison on the two padded levels, for both scalar laws. -/
def SpatialFittedBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∃ G : ℝ, 0 ≤ G ∧
    ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          SpatialTests P n F ω q a M K T κ A (trialS η M K T κ) J L δ η j₀ L₀ G c₀


variable {G : ℝ}

theorem spatial_design
    (red : Tiles.SpatialReduction M κ K (trialR η M K T κ) T L₀ G c₀ (TrialPoly.levelFloor T/4) j₀ τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K)
    (cst : Constants η J 1 L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 1 ≤ A) (pr : Tilt.Jet.Score.price η T κ ≤ D) (dn : 1 ≤ D) (fb : 1 ≤ D*fittedBase M T κ)
    (costs : FaceBudget η T K M (6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ))) A B H)
    (ba : TrialPoly.uniformPrice η T κ*fittedBase M T κ ≤ A)
    (ds : δ ≤ TrialPoly.shiftLimit T (trialCost (trialS η M K T κ) M))
    (we : ω.w = invoice F q A) (jl : 2*C+1 ≤ J) (fl : fee M K T κ ≤ L)
    (data : SpatialTests P n F ω q a M K T κ A (trialS η M K T κ) J L δ η j₀ L₀ G c₀) :
    DesignKernels P n F ω q a M K T κ A (trialS η M K T κ) J L δ := by
  have cost : ∀ j, expenses F q A j ≤ ω.w j := by
    intro j
    rw [we, invoice]
    linarith [(uniformWeights p).nn j]
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2,cst.eta]
  intro Y ok
  obtain ⟨d₄,d₂₂,d₆⟩ := fitted_relative_all mn cst.eta kp ku law loc lo rs ok.1 pa pr
  have words : Tilt.Jet.WordFit Y q a F (D*fittedBase M T κ) :=
    ⟨Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₄,
     Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₂₂,
     Tilt.Jet.fit_relative_words mn cst.eta kp ku law fac loc lo rs ok.1 pa dn d₆⟩
  have hw := Tilt.Jet.invoice_incidence costs.dn ap costs.da we
  have bound := fun r hx => Tilt.Jet.fit_faces_bound mn cst.eta kp ku law fac loc lo rs ok.1 pa
    costs.dn hw (Tilt.Jet.word_fit (zero_le_one.trans fb) words) costs.h1 (costs.h4 r hx) costs.h6 costs.fit
  refine ⟨bound 1 (Or.inl rfl),?_⟩
  intro ν hv
  obtain ⟨cmp₁,cmp₂⟩ := data Y ok ν hv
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
  exact ⟨hsize,
    Tiles.trial_spatial red rate mn cst.eta kp ku law fac loc lo rs rl p₁ ok ba ap we ds
      (by norm_num) hv (cmp₁ p₁),
    Tiles.trial_spatial red rate mn cst.eta kp ku law fac loc lo rs rl p₂ ok ba ap we ds
      (by norm_num) hv (cmp₂ p₂)⟩

end SparseRank
end Counts
end HD44.Six
