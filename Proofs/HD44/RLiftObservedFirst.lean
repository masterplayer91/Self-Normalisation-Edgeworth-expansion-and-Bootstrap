import HD44.RLiftObservedCore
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

/-- Reduction to the same first-horizontal differentiation budget as for
the fitted chart. The constant is subtracted before bounding the output. -/
theorem horizontal_first [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀)) (j : Fin p) (k : ℕ)
    (hc : (frame q (fun _ : Slot p => 0) (fun _ => le_rfl)).cost
      (graphAt P n q a x₀) (k+1) true (residual P n q a) ≤ B) :
    let y := graphAt P n q a x₀
    let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
    let g := vertFace P n j
    horizontalCost P n q a η T j x₀ k ≤
      firstBudget d y k (Winner.inverseCost η T) B (residual P n q a) (fun w => g w - g y) := by
  let y := graphAt P n q a x₀
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  let g := vertFace P n j
  let G := fun w => g w - g y
  have cg : ContDiffAt ℝ ∞ G y := (vert_smooth eq h.gate.safeX j _).sub contDiffAt_const
  have b : q < shiftedLevel P n q a x₀ := by rw [level_exact eq];exact h'.interior
  have hr : ContDiffAt ℝ ∞ R y := residual_smooth eq h (h.gate.qp.trans b)
  have slope : q ≤ Winner.inverseCost η T * vert R y := residual_slope eq h h'
  have hq := h.gate.qp
  have hp := Winner.inv_pos h.gate.ep h.gate.tp
  have nz : 0 < vert R y := pos_of_mul_pos_right (hq.trans_le slope) hp.le
  have c : |(along (d.axis none) R y)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Jet.Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos hq nz)]
    exact (div_le_iff₀ nz).mpr slope
  have vn : along (d.axis none) R y ≠ 0 := by
    rw [Jet.Frame.axis_along (t:=q⁻¹) _ _ rfl]
    exact mul_ne_zero (inv_ne_zero hq.ne') nz.ne'
  have hin := d.cost_inv y (smooth_along hr (d.axis none)) vn c k true
    ((d.component y k true R none).trans hc)
  have hn := d.pos y k true R
  have hl := TrialPoly.loss_mono hp.le hn ((d.mono y k true R).trans hc) k
  have lp := Jet.Frame.loss_nn hp.le ((d.pos y _ _ _).trans hc) k
  change (∑ i,Jet.Frame.loss (Winner.inverseCost η T) (d.cost y k true R) k *
    d.cost y k true (tangent R (d.axis i).1 g)) ≤ firstBudget d y k _ B R G
  rw [Fintype.sum_option,show (d.axis none).1 = 0 from rfl,TrialPoly.vertical_tangent,
    null_cost,mul_zero,zero_add,firstBudget,TrialPoly.horizontal,TrialPoly.horizontal,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←tangent_sub_const R g _ (g y)]
  exact mul_le_mul hl (d.cost_tangent y hr nz.ne' (t:=q⁻¹) (s:=none) rfl (inv_ne_zero hq.ne')
    cg true k hin (some i) (Or.inl rfl)) (d.pos y k true _) lp

end Observed
end Cubic
end Osc
end HD44.Six
