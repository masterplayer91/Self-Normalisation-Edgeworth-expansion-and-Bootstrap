import HD44.RBlockReduce
import HD44.RBlockPaymentRank
import HD44.RBlockObservedSheets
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

/-- Pay for the complete rank derivatives on the corrected graph.
The two correction sheets require only their positive-order terms. -/
theorem chart_reduction (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) :
    ChartReduction η M κ K b ρ := by
  intro T U V un n p hn hp P law F fac a ac q loc pos rw A ba ap δ ω we org line
  obtain ⟨rs,tiny,_⟩ := window_bills mn ep (step_pos ep) rw
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have rel := chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl
  have lp := Tilt.Jet.Score.price_one kp η T
  obtain ⟨orank,lr⟩ := observed_ranks (δ:=δ) mn ep kp ku law fac loc pos (step_pos ep)
    rw ac lp rel ba ap we
  obtain ⟨oc,lc⟩ := correction_from_sheets mn ep kp ku law loc pos (step_pos ep)
    rw ac lp rel un org line
  exact observed_from_parts mn ep kp ku law loc pos (step_pos ep)
    rw ac lp rel orank oc lr lc

/-- Conditional Theorem 4.4. These are three independent analytic inputs.
None of the relative Gaussian or uncorrected rank bounds are hypotheses. -/
theorem target_of_three_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (fit : FittedIntegralBounds η M κ K b ρ)
    (sheets : CorrectionDerivativeBounds η M κ K b ρ)
    (obs : ObservedIntegralBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_remaining_bounds ep eu mn kp ku bp ru
    (separate_remaining ep mn kp ku (chart_reduction ep mn kp ku) fit obs sheets)

end SparseRank
end Counts
end HD44.Six
