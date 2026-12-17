import HD44.RBlockObservedSheetPay
import HD44.RBlockInputs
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

/-- A pointwise sufficient condition for the correction derivative estimate.
The fixed exponential base B need only be covered by the eventual reserve A.
All derivatives are local to an individual fourth or paired sheet. -/
def CorrectionMinorBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ A in atTop, ∃ U : ℝ, 0 ≤ U ∧ ∃ V : ℝ, 0 ≤ V ∧
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          MinorSheetBounds P n M q a η T δ ω B U V

theorem correction_bounds_of_minors (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (mm : CorrectionMinorBounds η M κ K b ρ) :
    CorrectionDerivativeBounds η M κ K b ρ := by
  let T := locationCost η K
  let R := relativeWindow η M K T κ 1 (stepSize η)
  have rp : 0 < R := relativeWindow_pos mn ep kp K T _ (stepSize η)
  obtain ⟨B,bn,h⟩ := mm
  let H := Counts.price K T (B*fittedBase M T κ) + 1
  have hn : 0 ≤ H := add_nonneg (Real.exp_nonneg _) zero_le_one
  refine (h.and ((eventually_ge_atTop (B*fittedBase M T κ)).and
    (eventually_ge_atTop (1:ℝ)))).mono ?_
  rintro A ⟨⟨U,un,V,vn,hδ⟩,ba,ap⟩
  refine ⟨U*H,mul_nonneg un hn,V*H,hδ.mono ?_⟩
  rintro δ ⟨τ,tp,localBound⟩
  refine ⟨min τ R,lt_min tp rp,?_⟩
  intro n p _ _ rate rs P law a ac q loc lo pos F fac ω we
  obtain ⟨small,room⟩ := lt_min_iff.mp rate
  have tiny := (window_bills mn ep (step_pos ep) room).2.1
  exact sheets_of_minors mn ep kp ku law fac loc pos tiny rs ac bn ba ap we un vn
    (localBound n p small rs P law a ac q loc lo pos F fac ω we)

end SparseRank
end Counts
end HD44.Six
