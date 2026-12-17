import HD44.ObsPolyBudget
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


def relativeTolerance (η M K T κ B r : ℝ) :=
  min (r / (4*(|T|+1))) (η / (2*(|relativePrice η M K T κ B|+1)))

def relativeWindow (η M K T κ B r : ℝ) :=
  min (window η M K T κ) (exp (-(Mill.slack M / relativeTolerance η M K T κ B r))^4)

theorem relativeWindow_pos (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ)
    (K T B r : ℝ) : 0 < relativeWindow η M K T κ B r :=
  lt_min (window_pos mn ep kp _ _) (by positivity)

theorem window_bills (mn : 0 ≤ M) (ep : 0 < η) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ B r) :
    goalRate n p < window η M K T κ ∧
      T*widthGram n p M 4 ≤ r/4 ∧
      relativePrice η M K T κ B * widthGram n p M 4 ≤ η/2 := by
  have tol : 0 < relativeTolerance η M K T κ B r := by unfold relativeTolerance;positivity
  obtain ⟨a,b⟩ := lt_min_iff.mp rs
  obtain ⟨u,v⟩ := le_min_iff.mp (width_small mn tol b)
  have s : goalRate n p < 1 := by
    have t := (lt_min_iff.mp (lt_min_iff.mp a).1).1
    exact (smallness mn t).1
  have wn : 0 ≤ widthGram n p M 4 := by
    have e := eps_pos (n:=n) (p:=p)
    have l := log_pos s
    unfold widthGram
    positivity
  have x := (le_div_iff₀ (by positivity : 0 < 4*(|T|+1))).mp u
  have y := (le_div_iff₀ (by positivity : 0 < 2*(|relativePrice η M K T κ B|+1))).mp v
  refine ⟨a,?_,?_⟩
  · linarith only [wn,x,mul_le_mul_of_nonneg_right (le_abs_self T) wn]
  · linarith only [wn,y,mul_le_mul_of_nonneg_right
      (le_abs_self (relativePrice η M K T κ B)) wn]

end Observed
end Cubic
end Osc
end HD44.Six
