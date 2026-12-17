import HD44.PopRetPopulation
import HD44.PopRetFrozenTail
import HD44.PopRetExceptions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

theorem fullBase_meas (n : ℕ) [NeZero n] (F : Fin p → Cubic p)
    (V : ∀ j, Fin (F j).count → ℝ) (B : ℝ) (m : ℕ) :
    MeasurableSet (fullBase n F V B m) := by
  have mm (j : Fin p) (r : Fin (F j).count) :
      Measurable (fun X : Rows m p => after n F V X j r) :=
    measurable_const.add (Finset.measurable_sum _ (fun i _ =>
      ((F j).row_m n r).comp (measurable_pi_apply i)))
  simp only [fullBase,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun r =>
    measurableSet_le (mm j r).abs measurable_const
end Osc.Retain
end HD44.Six
