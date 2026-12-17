import HD44.RLiftObservedResidual
import HD44.ObsPolyWindow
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

/-- The observed output and the corrected cutoff are now handled by the
residual alone, before the implicit level is differentiated. Centrality at
the shifted levels follows from the existing relative Gaussian estimates. -/
theorem observed_from_residual (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ L r)
    (ac : a ∈ Set.Icc η (1-η))
    (lp : 1 ≤ L) (rel : RelativeCosts P n M q a L)
    (cen : OriginResidual P n q a A)
    (line : LineResidual P n M q a δ W B) :
    Horizontal P n q a η T (horizontalPrice η T A) ∧
      LineCost P n M q a η T δ W (linePrice η T B) := by
  obtain ⟨sm,tiny,room⟩ := window_bills mn ep rp rs
  have cost := cost_of_relative mn ep kp ku law loc pos tiny sm ac lp rel
  have reg := regime mn kp (lt_min_iff.mp sm).1
  constructor
  · obtain ⟨D,e,h,h'⟩ := origin_chart mn ep kp ku law loc pos tiny sm ac cost room
    have cl : withinChart P n M (gram D) := by
      rw [←e]
      exact close_zero mn law.mom reg.small
    exact horizontal_of_residual law.std loc e cl reg.cap h h' cen
  intro Y ok j v hv
  obtain ⟨D,e,h⟩ := central_line mn ep kp ku law loc pos tiny sm ok.1 hv
  have cl := close_line mn law.mom reg.small ok.1 hv
  rw [e] at cl
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have b := (shift_estimate mn ep kp ku law loc pos tiny sm ac ok.1 cost v hv).trans room
  have sh : padded η (a-correctionAt P n q a (v • centered P Y)) := by
    apply central_shift ac
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact marked_of_residual law.std loc e cl reg.cap (h _ pa) (h _ sh) (line Y ok j v hv)

end Observed
end Cubic
end Osc
end HD44.Six
