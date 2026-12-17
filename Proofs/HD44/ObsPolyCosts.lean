import HD44.ObsPolyFixed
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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}


/-- A dimension-uniform budget on Gaussian derivatives, prior to taking
implicit functions. The original sample size n fixes the scaling. -/
def CostBound (P : RowLaw p) (n : ℕ) [NeZero n] (M q a η T L : ℝ) :=
  ∀ D : Rows p p, withinChart P n M (gram D) →
    totalCost n D q a η T ≤ L

theorem shift_estimate (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (g : Mill.design P M Y)
    (cost : CostBound P n M q a η T L)
    (v : ℝ) (hv : v ∈ unitSeg) :
    |correctionAt P n q a (v • centered P Y)| ≤ L*widthGram n p M 4 := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have w := r.cap.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have c : Correction.Regular P M Y := ⟨mn,g,r.small,r.large,w,
    from_design law.std mn g r.small w⟩
  obtain ⟨D,h,ch⟩ := central_line mn ep kp ku law loc pos tiny rs g hv
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have cl := close_line mn law.mom r.small g hv
  rw [h] at cl
  have nn := (radius_nn c 0).trans (radius_small c 0)
  exact (correction_bound c law.mom hv h (ch _ pa)).trans
    (mul_le_mul_of_nonneg_right (cost D cl) nn)

theorem smooth_of_cost (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (g : Mill.design P M Y)
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2)
    (j : Fin p) : curveRegular P Y q a j :=
  smooth_curve mn ep kp ku law loc pos tiny rs ac g
    (fun v hv => (shift_estimate mn ep kp ku law loc pos tiny rs ac g cost v hv).trans room) j

end Observed
end Cubic
end Osc
end HD44.Six
