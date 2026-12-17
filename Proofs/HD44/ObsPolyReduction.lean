import HD44.ObsPolyDual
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


theorem line_fourth (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (tiny : T*widthGram n p M 4 ≤ r/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2)
    (line : LineCost P n M q a η T δ ω H) :
    PointwiseFourth P n M q a δ ω H := by
  intro Y ok j v hv
  obtain ⟨D,e,h⟩ := central_line mn ep kp ku law loc pos tiny rs ok.1 hv
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have b := (shift_estimate mn ep kp ku law loc pos tiny rs ac ok.1 cost v hv).trans room
  have sh : padded η (a-correctionAt P n q a (v • centered P Y)) := by
    apply central_shift ac
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact marked_fourth e (h _ pa) (h _ sh) (line Y ok j v hv)

/-- No smoothness, Taylor remainder, path certificate or empirical polynomial
is supplied by the caller. The size hypotheses are on ordinary derivatives
of the residual before the corrected cutoff is solved for. -/
theorem population_witness_fixed {F : Counts.Mat p} (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ)
    (ku : 0 < K) (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (tiny : T*widthGram n p M 4 ≤ r/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2)
    (center : OriginCost P n q a η T A) (z : massPrice M (2*A) ≤ R)
    (line : LineCost P n M q a η T δ ω H)
    (jet : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a))
    (kernel : KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
      (goalRate n p) (fun _ => 0) (popApprox P n F q a)) :
    Nonempty (PopulationKernel P n F ω q a M T κ δ B R (shiftMass ((1+4*M)^4) H)) := by
  obtain ⟨D,e,h,h'⟩ := origin_chart mn ep kp ku law loc pos tiny rs ac cost room
  exact population_witness mn ep kp ku law loc pos tiny rs ac cost room
    (origin_mass e h h' center) z
    (line_fourth mn ep kp ku law loc pos tiny rs ac cost room line) jet kernel

end Observed
end Cubic
end Osc
end HD44.Six
