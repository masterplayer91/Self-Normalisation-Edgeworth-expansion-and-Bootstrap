import HD44.ObsPolyHorizontal
import HD44.TrialPolyUniform
import HD44.RMassScale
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

/-- The dimensionless residual bounds at the origin. The derivative in
the horizontal direction keeps the additional factor q / √D. -/
def OriginResidual (P : RowLaw p) (n : ℕ) (q a B : ℝ) :=
  let y := graphAt P n q a 0
  let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  d.cost y 3 true R ≤ B ∧ √(Dsize n p) * horizontal d y 2 R ≤ q*B

/-- The residual estimate along the path, with one marked label. -/
def MarkedResidual (P : RowLaw p) (n : ℕ) (q a : ℝ) (W : Weights p C)
    (j : Fin p) (B : ℝ) (x : Slot p → ℝ) :=
  let y := graphAt P n q a x
  ∀ k : Fin p,∀ r : ℝ, ∀ rn : 0 ≤ r,
    r*(W.w k + if k=j then 1 else 0) ≤ 1 →
      (frame q (mark k r) (mark_nn k rn)).cost y 4 true (residual P n q a) ≤ B

theorem tangent_sub_const {ι : Type} [Fintype ι] (R g : (ι → ℝ) × ℝ → ℝ) (v : ι → ℝ) (c : ℝ) :
    tangent R v (fun w => g w - c) = tangent R v g := by
  funext y
  simp only [tangent,horiz,vert,along,fderiv_sub_const]

theorem null_cost {ι : Type} [Fintype ι]
    (d : Jet.Frame (Option ι) ((ι → ℝ) × ℝ)) (y : (ι → ℝ) × ℝ) (k : ℕ) :
    d.cost y k true 0 = 0 := d.zero_cost y k true

end Observed
end Cubic
end Osc
end HD44.Six
