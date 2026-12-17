import HD44.RBlockObservedRank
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

variable {A' B' : ℝ}


theorem origin_from_parts [NeZero m] (eq : scatter P n 0 = gram D)
    (h : Central n D q η T a) (h' : Central n D q η T (a-correctionAt P n q a 0))
    (hr : OriginRank P n q a A) (hc : OriginCorrection P n q a A') :
    OriginResidual P n q a (A+A') := by
  let y := graphAt P n q a 0
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  have yp : 0 < y.2 := by
    change 0 < shiftedLevel P n q a 0
    rw [level_exact eq]
    exact h.gate.qp.trans h'.interior
  have sm := MinorSum.smooth (y:=y) eq h yp
  have cs : ContDiffAt ℝ ∞ (correctionAt P n q a) y.1 :=
    smooth_correction eq h (block_regular h.gate.safeX h.reg) (event_regular h.gate.safeX h.reg)
  constructor
  · have u := (MinorSum.full d y 3).bound sm cs
    rw [HorizontalOnly.cost cs] at u
    exact u.trans (add_le_add hr.1 hc.1)
  · have u := (MinorSum.first d y 2).bound sm cs
    rw [HorizontalOnly.first cs] at u
    refine (mul_le_mul_of_nonneg_left u (sqrt_nonneg _)).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add hr.2 hc.2

theorem marked_from_parts [NeZero m] (eq : scatter P n (v • centered P Y) = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a (v • centered P Y)))
    (ok : good P M 1 δ W Y) (j : Fin p) (hv : v ∈ unitSeg)
    (hr : LineRank P n M q a δ W B) (hc : LineCorrection P n M q a δ W B') :
    MarkedResidual P n q a W j (B+B') (v • centered P Y) := by
  let y := graphAt P n q a (v • centered P Y)
  have yp : 0 < y.2 := by
    change 0 < shiftedLevel P n q a (v • centered P Y)
    rw [level_exact eq]
    exact h.gate.qp.trans h'.interior
  have sm := MinorSum.smooth (y:=y) eq h yp
  have cs : ContDiffAt ℝ ∞ (correctionAt P n q a) y.1 :=
    smooth_correction eq h (block_regular h.gate.safeX h.reg) (event_regular h.gate.safeX h.reg)
  intro l r rn bound
  let d := frame q (mark l r) (mark_nn l rn)
  have u := (MinorSum.full d y 4).bound sm cs
  rw [HorizontalOnly.cost cs] at u
  exact u.trans (add_le_add (hr Y ok j v hv l r rn bound) (hc Y ok j v hv l r rn bound))

end Observed
end Cubic
end Osc
end HD44.Six
