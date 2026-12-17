import HD44.RBlockObservedSheetCost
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


/-- No additional zeroth-order hypothesis on either sheet is needed.
The central window already pays for the value, including on the entire line. -/
theorem correction_from_sheets (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ L r)
    (ac : a ∈ Set.Icc η (1-η))
    (lp : 1 ≤ L) (rel : RelativeCosts P n M q a L)
    (ha : 0 ≤ A) (org : OriginSheets P n q a A)
    (line : LineSheets P n M q a δ W B) :
    OriginCorrection P n q a (1+T*A) ∧ LineCorrection P n M q a δ W (1+B) := by
  obtain ⟨sm,tiny,room⟩ := window_bills mn ep rp rs
  have cost := cost_of_relative mn ep kp ku law loc pos tiny sm ac lp rel
  have reg := regime mn kp (lt_min_iff.mp sm).1
  have one : η/2 ≤ 1 := by linarith only [ac.1,ac.2]
  constructor
  · obtain ⟨D,e,h,_⟩ := origin_chart mn ep kp ku law loc pos tiny sm ac cost room
    have cl : withinChart P n M (gram D) := by
      rw [←e]
      exact close_zero mn law.mom reg.small
    have nn := (abs_nonneg _).trans (shift_width (n:=n) mn law.mom reg.small (.cov 0 0))
    have val := (correction_zero mn law.mom reg e h).trans
      ((mul_le_mul_of_nonneg_right (cost D cl) nn).trans (room.trans one))
    exact origin_correction_of_sheets e h loc val ha org
  intro Y ok j v hv l r rn bound
  obtain ⟨D,e,h⟩ := central_line mn ep kp ku law loc pos tiny sm ok.1 hv
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have val := (shift_estimate mn ep kp ku law loc pos tiny sm ac ok.1 cost v hv).trans
    (room.trans one)
  let d := slotFrame (mark l r) (mark_nn l rn)
  rw [Sheets.split d _ 3]
  exact add_le_add val ((positive_of_sheets e (h _ pa) d 3).trans
    (line Y ok j v hv l r rn bound))

end Observed
end Cubic
end Osc
end HD44.Six
