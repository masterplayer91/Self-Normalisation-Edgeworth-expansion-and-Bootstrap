import HD44.ObsPolyLayer
import HD44.ObsPolyLow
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


open scoped ContDiff

/-- The Gaussian frame dimension m need not equal the original sample
size n. The Bonferroni truncation and rates still use n. -/
theorem central_chart [NeZero m] (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (cl : withinChart P n M (gram D)) (pa : padded η a) : Central n D q η T a := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have sy := safe_of_chart law.std r cl
  have lo := low_of_chart law.spec law.std kp.le ku ep.le pos loc r.cap tiny sy cl
  have g : Winner.Gate D q η T := ⟨sy,ep,loc.sp,zero_lt_one.trans_le loc.Ap,lo,loc.price⟩
  exact Tilt.central g (regular_of_chart mn kp law r cl) (window_small kp rs)
    (fun _ => error_of_chart mn kp ku law loc cl r) pa

theorem central_line (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ) (g : Mill.design P M Y) (hv : v ∈ unitSeg) :
    ∃ D : Rows p p,scatter P n (v • centered P Y) = gram D ∧
      ∀ α,padded η α → Central n D q η T α := by
  obtain ⟨D,h⟩ := line_factor P Y hv
  have r := regime mn kp (lt_min_iff.mp rs).1
  have a := close_line mn law.mom r.small g hv
  rw [h] at a
  exact ⟨D,h,fun _ => central_chart mn ep kp ku law loc pos tiny rs a⟩

theorem smooth_line_response (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ) (g : Mill.design P M Y) (hv : v ∈ unitSeg)
    (pa : padded η a) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (responseAt n (scatter P n (v • centered P Y)) q a I) 0 := by
  obtain ⟨D,h,c⟩ := central_line mn ep kp ku law loc pos tiny rs g hv
  rw [h,response_gram]
  exact Jet.response_smooth (c _ pa) hi

end Observed
end Cubic
end Osc
end HD44.Six
