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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

/-- Reduction with a positive explicit rate window. The only local
Gaussian input for keeping the corrected quantile interior consists
of relative bounds for nonempty active direction lists. -/
theorem population_witness_relative {F : Counts.Mat p} (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ)
    (ku : 0 < K) (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (rp : 0 < r)
    (rs : goalRate n p < relativeWindow η M K T κ L r)
    (ac : a ∈ Set.Icc η (1-η))
    (lp : 1 ≤ L) (rel : RelativeCosts P n M q a L)
    (center : Horizontal P n q a η T A) (z : massPrice M (2*A) ≤ R)
    (line : LineCost P n M q a η T δ ω H)
    (jet : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a))
    (kernel : KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
      (goalRate n p) (fun _ => 0) (popApprox P n F q a)) :
    Nonempty (PopulationKernel P n F ω q a M T κ δ B R (shiftMass ((1+4*M)^4) H)) := by

  obtain ⟨sm,tiny,room⟩ := window_bills mn ep rp rs
  have cost := cost_of_relative mn ep kp ku law loc pos tiny sm ac lp rel
  exact population_witness_horizontal mn ep kp ku law loc pos tiny sm ac cost room
    center z line jet kernel

end Observed
end Cubic
end Osc
end HD44.Six
