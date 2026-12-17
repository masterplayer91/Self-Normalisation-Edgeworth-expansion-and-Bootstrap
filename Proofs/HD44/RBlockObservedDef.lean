import HD44.RLiftObserved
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


/-- A single covariance minor evaluated directly on the observed moment array. -/
def rankMinor (P : RowLaw p) (n : ℕ) (I : Finset (Fin p)) (y : Space p) :=
  hits (localRows (scatter P n y.1) I).2 y.2 I

def rankTotal (P : RowLaw p) (n : ℕ) (cost : (Space p → ℝ) → ℝ) :=
  ∑ h ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard h,
    cost (rankMinor P n I)

/-- The correction lives on the horizontal moment array alone. -/
def slotFrame (J : Slot p → ℝ) (nn : ∀ i,0 ≤ J i) :
    Jet.Frame (Slot p) (Slot p → ℝ) where
  axis := TrialPoly.basisVec
  mark := J
  nn := nn

def OriginRank (P : RowLaw p) (n : ℕ) (q a A : ℝ) :=
  let y := graphAt P n q a 0
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  rankTotal P n (d.cost y 3 true) ≤ A ∧
    √(Dsize n p) * rankTotal P n (horizontal d y 2) ≤ q*A

def OriginCorrection (P : RowLaw p) (n : ℕ) (q a A : ℝ) :=
  let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
  let f := correctionAt P n q a
  d.cost 0 3 true f ≤ A ∧
    √(Dsize n p) * (∑ i, d.cost 0 2 true (along (d.axis i) f)) ≤ q*A

def LineRank (P : RowLaw p) (n : ℕ) (M q a δ : ℝ) (W : Weights p C) (B : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ W Y → ∀ j, ∀ v ∈ unitSeg,
    let y := graphAt P n q a (v • centered P Y)
    ∀ k : Fin p, ∀ r : ℝ, ∀ rn : 0 ≤ r,
      r*(W.w k + if k=j then 1 else 0) ≤ 1 →
        rankTotal P n ((frame q (mark k r) (mark_nn k rn)).cost y 4 true) ≤ B

def LineCorrection (P : RowLaw p) (n : ℕ) (M q a δ : ℝ) (W : Weights p C) (B : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ W Y → ∀ j, ∀ v ∈ unitSeg,
    ∀ k : Fin p, ∀ r : ℝ, ∀ rn : 0 ≤ r,
      r*(W.w k + if k=j then 1 else 0) ≤ 1 →
        (slotFrame (mark k r) (mark_nn k rn)).cost (v • centered P Y) 4 true
          (correctionAt P n q a) ≤ B

end Observed
end Cubic
end Osc
end HD44.Six
