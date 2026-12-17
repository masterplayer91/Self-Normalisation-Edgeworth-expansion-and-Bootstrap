import HD44.ObsPolyEvents
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Counts.SparseRank.TrialPoly (branch_smooth firstCross)
variable {Q : CovArray p}


theorem smooth_along_line (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (g : Mill.design P M Y)
    (hv : v ∈ unitSeg) (sh : |correctionAt P n q a (v • centered P Y)| ≤ η/2)
    (j : Fin p) :
    ContDiffAt ℝ ∞ (movingFace P n q a j) (v • centered P Y) := by
  obtain ⟨D,h,c⟩ := central_line mn ep kp ku law loc pos tiny rs g hv
  have ctrl := c a (by constructor <;> linarith [ac.1,ac.2])
  have shift : padded η (a-correctionAt P n q a (v • centered P Y)) := by
    apply central_shift ac
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact smooth_face h ctrl (block_regular ctrl.gate.safeX ctrl.reg)
    (event_regular ctrl.gate.safeX ctrl.reg) (c _ shift) j

/-- The entire line of empirical ordered moments stays in the smooth
Gaussian domain, provided the shifted level remains in its padded interval. -/
theorem smooth_curve (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (g : Mill.design P M Y)
    (sh : ∀ v ∈ unitSeg, |correctionAt P n q a (v • centered P Y)| ≤ η/2)
    (j : Fin p) : curveRegular P Y q a j :=
  fun v hv => (smooth_along_line mn ep kp ku law loc pos tiny rs ac g hv (sh v hv) j).of_le (by
    change ((4:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)

end Observed
end Cubic
end Osc
end HD44.Six
