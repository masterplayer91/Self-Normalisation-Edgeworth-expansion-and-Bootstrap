import HD44.RLiftObservedFirst
import HD44.RLiftObservedOutput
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

def LineResidual (P : RowLaw p) (n : ℕ) (M q a δ : ℝ) (W : Weights p C) (B : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ W Y → ∀ j,∀ v ∈ unitSeg,
    MarkedResidual P n q a W j B (v • centered P Y)

theorem horizontal_of_residual [NeZero m] (std : standardRows P) (loc : Location n p q T)
    (eq : scatter P n 0 = gram D) (cl : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2)
    (h : Central n D q η T a) (h' : Central n D q η T (a-correctionAt P n q a 0))
    (org : OriginResidual P n q a B) : Horizontal P n q a η T (horizontalPrice η T B) := by
  let y := graphAt P n q a 0
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  have ip := (Winner.inv_pos h.gate.ep h.gate.tp).le
  have bn : 0 ≤ B := (d.pos y 3 true R).trans org.1
  intro j k hk
  have hc := (d.increase y (show k+1 ≤ 3 by omega) true R).trans org.1
  have first := horizontal_first eq h h' j k hc
  obtain ⟨g,u⟩ := observed_output std loc eq cl small h' j (fun _ => 0)
    (fun _ => le_rfl) (by norm_num) k (by omega)
  exact (mul_le_mul_of_nonneg_left first (sqrt_nonneg _)).trans
    (firstBudget_scaled loc hk ip bn le_rfl org.2 g u)

theorem marked_of_residual [NeZero m] (std : standardRows P) (loc : Location n p q T)
    (eq : scatter P n x₀ = gram D) (cl : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀))
    (line : MarkedResidual P n q a W j B x₀) :
    MarkedCost P n q a η T W j (linePrice η T B) x₀ := by
  intro l r rn bound
  let y := graphAt P n q a x₀
  let d := frame q (mark l r) (mark_nn l rn)
  have ip := (Winner.inv_pos h.gate.ep h.gate.tp).le
  have cr := line l r rn bound
  have rr := d.pos y 4 true (residual P n q a)
  have gr := d.pos y 4 true (fun w => vertFace P n j w - vertFace P n j y)
  have cg := (observed_output std loc eq cl small h' j _ (mark_nn l rn)
    (mark_diagonal rn bound) 3 le_rfl).1
  have inc := TrialPoly.loss_mono ip rr cr 4
  have ln := Jet.Frame.loss_nn ip (rr.trans cr) 4
  unfold unshiftedCost
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul inc cg (mul_nonneg loc.sp.le gr) ln

end Observed
end Cubic
end Osc
end HD44.Six
