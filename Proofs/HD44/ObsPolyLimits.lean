import HD44.ObsPolySigns
import HD44.TrialPolySign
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
open Counts.SparseRank.TrialPoly (branch_smooth firstCross)
variable {Q : CovArray p}

abbrev Input (p : ℕ) := CovArray p × ℝ × Params p

def centerQ (z : Input p) := sym z.1
def limits (z : Input p) (i : Fin p) := z.2.1 * √(append (centerQ z) z.2.2 i i)
def shifted (σ : I → Bool) (z : Input p) := threshold (limits z) z.2.2.1 z.2.2.2 σ


theorem center_symm (z : Input p) (i j : Fin p) : centerQ z i j = centerQ z j i := by
  simp only [centerQ,sym,add_comm]

theorem center_smooth (p : ℕ) : ContDiff ℝ ∞ (@centerQ p) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  have a (i j : Fin p) : ContDiff ℝ ∞ (fun z : Input p => z.1 i j) :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin p → ℝ) i).comp contDiff_fst)
  exact ((a i j).add (a j i)).div_const _

theorem center_zero (D : Rows m p) (r : ℝ) : centerQ (gram D,r,0) = gram D := sym_gram D

theorem append_zero (D : Rows m p) (r : ℝ) :
    append (centerQ (gram D,r,0)) 0 = gram D := by
  rw [center_zero]
  funext i j
  simp [append]

theorem limits_smooth (sd : safe D) (i : Fin p) :
    ContDiffAt ℝ ∞ (fun z => limits z i) (gram D,r,0) := by
  have a : ContDiff ℝ ∞ (fun z : Input p => z.2.2.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd.snd.fst
  have b : ContDiff ℝ ∞ (fun z : Input p => z.2.2.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd.snd.snd
  have c := (contDiff_pi.mp (contDiff_pi.mp (center_smooth p) i) i)
  have ps : 0 < append (centerQ (gram D,r,0)) 0 i i := by
    rw [append_zero,←Real.sqrt_pos,←norm_gram]
    exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd i))
  exact contDiffAt_snd.fst.mul ((((c.add (a.mul a)).add (b.mul b)).contDiffAt).sqrt ps.ne')

theorem shifted_smooth (sd : safe D) (σ : I → Bool) :
    ContDiffAt ℝ ∞ (shifted σ) (gram D,r,0) := by
  rw [contDiffAt_pi]
  intro j
  have a : ContDiff ℝ ∞ (fun z : Input p => z.2.2.1 j) :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst
  have b : ContDiff ℝ ∞ (fun z : Input p => z.2.2.2 j) :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.snd
  have c := limits_smooth (r:=r) sd j
  by_cases hj : j ∈ I
  · cases h : σ ⟨j,hj⟩
    · simpa only [shifted,threshold,dif_pos hj,h,Bool.false_eq_true,if_false] using
        c.add (a.add b).contDiffAt
    · simpa only [shifted,threshold,dif_pos hj,h,if_true] using c.sub (a.add b).contDiffAt
  simpa only [shifted,threshold,dif_neg hj] using c

theorem shifted_pos (sd : safe D) (rp : 0 < r) (σ : I → Bool) (i : Fin p) :
    0 < shifted σ (gram D,r,0) i := by
  have b : 0 < limits (gram D,r,0) i := by
    change 0 < r * √(append (centerQ (gram D,r,0)) 0 i i)
    rw [append_zero,←norm_gram]
    exact mul_pos rp (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd i)))
  simp [shifted,threshold,b]

theorem signs_event (z : Input p) (rp : 0 < z.2.1) :
    eventAt I z = ∑ σ : I → Bool,TrialPoly.sector (centerQ z) (shifted σ z) I σ :=
  signed_sum _ I _ _ _ rp

end Observed
end Cubic
end Osc
end HD44.Six
