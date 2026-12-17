import HD44.GJetFaces
import HD44.SeparateCosts
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)

theorem invoice_incidence {D : ℝ} (an : 0 ≤ D) (ap : 1 ≤ A) (da : D ≤ A)
    (we : W.w = invoice F q A) : ∀ j, incidenceCost F q D j ≤ W.w j := by
  intro j
  have nn := (uniformWeights p).nn j
  rw [we,invoice]
  refine le_trans ?_ ((le_add_of_nonneg_left nn).trans (le_add_of_nonneg_right nn))
  unfold incidenceCost expenses OrdinaryWildThreeHalves.AdaptiveSieve.coeff
  apply sum_le_sum
  intro I _
  split
  · have h : cover (table F q) D I ≤ cover (table F q) A I :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ an da _) (joint_nn (table_nn _ _) _)
    exact mul_le_mul (show 1 ≤ factorCost A (I.card+1) from one_le_pow₀ ap) h
      (cover_nn (table_nn _ _) an _) (fc_nn ap _)
  · exact le_rfl

end HD44.Six.Counts.SparseRank.Tilt.Jet
