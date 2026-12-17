import HD44.RLiftObservedPrice
import HD44.RLiftObservedDiagonal
import HD44.RInterOutputPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

def diagonalPrice (η T : ℝ) := TrialPoly.outputPrice (Tilt.Jet.scaleFactor η T) T

theorem diagonalPrice_nn (η : ℝ) (ht : 1 ≤ T) : 0 ≤ diagonalPrice η T :=
  TrialPoly.outputPrice_nn (zero_le_one.trans (scaleFactor_one η ht)) ht

def horizontalPrice (η T B : ℝ) :=
  firstPrice (Winner.inverseCost η T) B (diagonalPrice η T) T

def linePrice (η T B : ℝ) :=
  Jet.Frame.loss (Winner.inverseCost η T) B 4 * diagonalPrice η T

theorem horizontalPrice_nn (ep : 0 < η) (ht : 1 ≤ T) (bn : 0 ≤ B) :
    0 ≤ horizontalPrice η T B :=
  firstPrice_nn (Winner.inv_pos ep (zero_lt_one.trans_le ht)).le bn (diagonalPrice_nn η ht) T

theorem linePrice_nn (ep : 0 < η) (ht : 1 ≤ T) (bn : 0 ≤ B) : 0 ≤ linePrice η T B :=
  mul_nonneg (Jet.Frame.loss_nn (Winner.inv_pos ep (zero_lt_one.trans_le ht)).le bn 4)
    (diagonalPrice_nn η ht)

/-- On the observed line only one input coordinate appears in the
diagonal square root. The uncentered constant drops out of every derivative. -/
theorem observed_output [NeZero m] (std : standardRows P) (loc : Location n p q T)
    (eq : scatter P n x₀ = gram D) (cl : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2)
    (h' : Central n D q η T (a-correctionAt P n q a x₀))
    (j : Fin p) (J : Slot p → ℝ) (nn : ∀ s,0 ≤ J s) (hj : J (.cov j j) ≤ 4)
    (k : ℕ) (hk : k ≤ 3) :
    let y := graphAt P n q a x₀
    let d := frame q J nn
    let G := fun w => vertFace P n j w - vertFace P n j y
    q * d.cost y (k+1) true G ≤ diagonalPrice η T ∧
      Dsize n p * TrialPoly.horizontal d y k G ≤ diagonalPrice η T * q := by
  let y := graphAt P n q a x₀
  have ht : |y.2| ≤ Tilt.Jet.scaleFactor η T * q := by
    change |shiftedLevel P n q a x₀| ≤ _
    rw [level_exact eq,abs_of_pos (loc.sp.trans h'.interior)]
    exact Tilt.Jet.cut_scale h' loc
  have g : (fun w => vertFace P n j w - vertFace P n j y) =
      TrialPoly.fittedDifference (.cov j j) (diagonalStart P n j) 1 (Dsize n p) y := by
    funext w
    rw [vertical_affine,vertical_affine]
    rfl
  obtain ⟨hl,hu⟩ := diagonal_range std eq cl small j
  dsimp only
  rw [g]
  exact TrialPoly.difference_cost (nn:=nn) loc hj zero_le_one (by norm_num) ht hl hu k hk

end Observed
end Cubic
end Osc
end HD44.Six
