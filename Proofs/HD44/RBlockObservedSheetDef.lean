import HD44.RBlockObserved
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


/-- Start at a derivative. The first mark is charged once, with all later
marks suppressed on that term. This excludes the value of the function. -/
def positiveCost (d : Jet.Frame (Slot p) (Slot p → ℝ)) (x : Slot p → ℝ)
    (k : ℕ) (f : (Slot p → ℝ) → ℝ) :=
  ∑ i, (d.cost x k true (along (d.axis i) f) +
    d.mark i * d.cost x k false (along (d.axis i) f))

def sheetCharge (P : RowLaw p) (n : ℕ) (q a : ℝ)
    (d : Jet.Frame (Slot p) (Slot p → ℝ)) (x : Slot p → ℝ)
    (k : ℕ) (I : Finset (Fin p)) :=
  positiveCost d x k (fun y => fourSheet P n q a y I) +
    positiveCost d x k (fun y => pairedSheet P n q a y I)

def sheetTotal (P : RowLaw p) (n : ℕ) (q a : ℝ)
    (d : Jet.Frame (Slot p) (Slot p → ℝ)) (x : Slot p → ℝ) (k : ℕ) :=
  ∑ h ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard h,
    sheetCharge P n q a d x k I

def OriginSheets (P : RowLaw p) (n : ℕ) (q a A : ℝ) :=
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  √(Dsize n p) * sheetTotal P n q a d 0 2 ≤ q*A

def LineSheets (P : RowLaw p) (n : ℕ) (M q a δ : ℝ) (W : Weights p C) (B : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ W Y → ∀ j, ∀ v ∈ unitSeg,
    ∀ k : Fin p, ∀ r : ℝ, ∀ rn : 0 ≤ r,
      r*(W.w k + if k=j then 1 else 0) ≤ 1 →
        sheetTotal P n q a (slotFrame (mark k r) (mark_nn k rn)) (v • centered P Y) 3 ≤ B

end Observed
end Cubic
end Osc
end HD44.Six
