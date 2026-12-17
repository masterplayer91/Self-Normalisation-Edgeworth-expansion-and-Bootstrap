import HD44.AnalyticTarget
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

/-- Select a single comparison constant before any of the calibration constants.
Only bounds on the fitted and the population data remain in this predicate. -/
def UniformAnalyticFor (η M κ K b ρ D : ℝ) : Prop :=
  let T := locationCost η K
  ∃ S : ℝ, 0 ≤ S ∧ ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ H : ℝ, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop,
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ L₀ : ℝ, 0 ≤ L₀ ∧
    ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          DesignData P n F ω q a M K T κ A S J L δ η D R₀ j₀ L₀ c₀ ∧
          PopulationData P n F ω q a M T κ δ B Z H η D

theorem fittedBase_one (kp : 0 < κ) (tn : 0 ≤ T) (M : ℝ) : 1 ≤ fittedBase M T κ := by
  unfold fittedBase base expBase
  refine one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (block_price_nn kp)) ?_
  refine one_le_mul_of_one_le_of_one_le ?_ (shiftBase_one tn kp _ _)
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (Real.one_le_exp_iff.mpr zero_le_one))
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr (by norm_num))

/-- The face prices are independent of both the invoice and the trial parameters.
This allows them to be fixed before the rest of the constants are selected. -/
theorem eventually_face_budget (η T K M : ℝ) (dn : 0 ≤ D) :
    ∃ U : ℝ, ∀ᶠ A in atTop, ∀ᶠ B in atTop, FaceBudget η T K M D A B U := by
  let f : ℝ → ℝ := fun r =>
    |r| * (Tilt.Jet.factor η T K D 4 * 2 / 24) + Tilt.Jet.factor η T K D 4 * 2 / 8
  let g := Tilt.Jet.factor η T K D 6 * 2 / 144 / 2
  let h := (1+M) * (4*(Tilt.Jet.factor η T K D 4/24) + 6*(Tilt.Jet.factor η T K D 6/144))
  have ev : ∀ᶠ U : ℝ in atTop, 1 ≤ U ∧ f 1 ≤ U ∧ f (Wild45.raw W₁ 4) ≤ U ∧
      f (Wild45.raw W₂ 4) ≤ U ∧ g ≤ U ∧ h ≤ U := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (f 1),
      eventually_ge_atTop (f (Wild45.raw W₁ 4)),eventually_ge_atTop (f (Wild45.raw W₂ 4)),
      eventually_ge_atTop g,eventually_ge_atTop h] with U h1 h41 h42 h43 h6 hp
    exact ⟨h1,h41,h42,h43,h6,hp⟩
  obtain ⟨U,h1,h41,h42,h43,h6,hp⟩ := ev.exists
  refine ⟨U,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (4*amplitude M * (U*D))]
    with A da fit
  filter_upwards [eventually_ge_atTop (2*(U*D))] with B pop
  refine ⟨dn,da,h1,?_,h6,hp,by linarith only [fit],by linarith only [pop]⟩
  rintro r (rfl|rfl|rfl)
  · exact h41
  · exact h42
  · exact h43

end SparseRank
end Counts
end HD44.Six
