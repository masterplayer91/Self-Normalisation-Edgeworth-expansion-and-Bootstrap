import HD44.RBlockFit
import HD44.RatioTarget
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
def FittedComparisons (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ η j₀ L₀ c₀ : ℝ) : Prop :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      (padded η (a-c-L*V+d+z) →
        TrialPoly.Comparison ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1 j₀ L₀ c₀) ∧
      (padded η (a-c+L*V-d-z) →
        TrialPoly.Comparison ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1) j₀ L₀ c₀)


open TrialPoly (outerPrice uniformPrice fittedFourthPrice fittedCenterPrice)

def trialS (η M K T κ : ℝ) := max 1 (fittedFourthPrice η T (outerPrice η M K T κ))
def trialR (η M K T κ : ℝ) := max 1 (fittedCenterPrice η T (outerPrice η M K T κ))

theorem trial_of_comparisons (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : ω.w = invoice F q A)
    (cmp : FittedComparisons P n F ω q a M K T κ A (trialS η M K T κ) J L δ η j₀ L₀ c₀) :
    TrialInputs P n F ω q a M K T κ A (trialS η M K T κ) J L δ η (trialR η M K T κ) j₀ L₀ c₀ := by
  intro Y ok _ ν hv
  have bn := zero_le_one.trans (TrialPoly.uniformPrice_one η κ loc.Ap)
  have both (t σ : ℝ) (pa : padded η t) :
      TrialPoly.Comparison ν Y F ω q a t A M (trialS η M K T κ) T κ σ j₀ L₀ c₀ →
      TrialPoly.TrialData ν Y F ω q a t A M (trialS η M K T κ) T κ σ η (trialR η M K T κ) j₀ L₀ c₀ := by
    obtain ⟨sb,cb⟩ := TrialPoly.fitted_blocks mn ep kp ku law loc lo rs pa ok.1
    exact TrialPoly.trial_of_blocks mn ep kp ku law fac loc lo rs rl pa ok bn ba ap we sb cb
      (TrialPoly.fitted_line mn ep kp ku law loc lo rs rl pa ok.1)
      (le_max_right _ _) (le_max_right _ _)
  obtain ⟨l,r⟩ := cmp Y ok ν hv
  exact ⟨fun pa => both _ _ pa (l pa),fun pa => both _ _ pa (r pa)⟩

theorem fitted_incidence (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (ok : good P M 1 δ ω Y)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : ω.w = invoice F q A)
    (I : Finset (Fin p)) :
    TrialPoly.FaceBounds n (TrialPoly.chart Y q t) I ω
      (TrialPoly.markedFacePrice η T K (uniformPrice η T κ) M κ) := by
  obtain ⟨sb,cb⟩ := TrialPoly.fitted_blocks mn ep kp ku law loc lo rs pa ok.1
  exact TrialPoly.paid_faces mn ep kp ku law fac loc lo rs pa ok
    (zero_le_one.trans (TrialPoly.uniformPrice_one η κ loc.Ap)) ba ap we sb cb I

end SparseRank
end Counts
end HD44.Six
