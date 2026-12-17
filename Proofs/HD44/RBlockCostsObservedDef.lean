import HD44.RBlockCosts
import HD44.RBlockObservedDef
import HD44.RBlockRescaleDef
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
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

open TrialPoly (Arr Coord Spec basisVec covar marking marking_nn stretched)
variable {a₀ : ℝ} {f g : Spec p → ℝ} {z₀ : Spec p} {J : Slot p → ℝ} {jn : ∀ i, 0 ≤ J i}
/-- Realize the observed base Gram as a trial chart with p rows. -/
def trialOffset (n : ℕ) (D : Rows p p) : Arr p :=
  fun ij => mu p p ^ 2 * gram (TrialPoly.rescaled n D) ij.1 ij.2 / 34

theorem trialOffset_eq (n : ℕ) (D : Rows p p) :
    TrialPoly.scatterAt (0 : Rows p p) (trialOffset n D) = gram (TrialPoly.rescaled n D) := by
  funext i j
  have h : gram (TrialPoly.rescaled n D) j i = gram (TrialPoly.rescaled n D) i j := by
    simp only [gram,mul_comm (TrialPoly.rescaled n D _ j)]
  have hz : gram (trim (0 : Rows p p)) i j = 0 := by simp [gram,trim,core]
  simp only [TrialPoly.scatterAt,trialOffset,h,hz]
  have hp := mu_pos (n:=p) (p:=p)
  field_simp
  ring

def MinorWords (n : ℕ) [NeZero n] (D : Rows p p) (q t : ℝ) (I : Finset (Fin p)) (B : ℝ) :=
  ∀ vs : List (Option (Coord p)), vs.length ≤ 4 →
    |jet (vs.map (stretched p p q))
      (TrialPoly.block (0 : Rows p p) (trialOffset n D) I) (0,cut n D q t)| ≤
        B^I.card * |diagonal n D q t I|

def obsCharge (n : ℕ) [NeZero n] (D : Rows p p) (q t H : ℝ)
    (J : Fin p → ℝ) (I : Finset (Fin p)) :=
  (1 + ∑ i ∈ I,J i) * (H^I.card * |diagonal n D q t I|)

/-- Coordinate projection from moment slots to ordered covariance entries. -/
def toCov (p : ℕ) : Space p →L[ℝ] Spec p :=
  (ContinuousLinearMap.pi (fun i : Coord p =>
    (ContinuousLinearMap.proj (covar i) : (Slot p → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Slot p → ℝ) ℝ))).prod (ContinuousLinearMap.snd ℝ (Slot p → ℝ) ℝ)

def toTrial (n p : ℕ) [NeZero n] [NeZero p] : Spec p →L[ℝ] Spec p :=
  ((Dsize p p / (34*Dsize n p)) • ContinuousLinearMap.fst ℝ (Arr p) ℝ).prod
    (ContinuousLinearMap.snd ℝ (Arr p) ℝ)

def observedBlock (n : ℕ) [NeZero n] (D : Rows p p) (I : Finset (Fin p)) (z : Spec p) :=
  TrialPoly.block (0 : Rows p p) (trialOffset n D) I (toTrial n p z)

end Observed
end Cubic
end Osc
end HD44.Six
