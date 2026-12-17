import HD44.ObsPolyCentral
import HD44.TrialPolyInverse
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


/-- Extend the chart off symmetric matrices without choosing an eigenbasis. -/
def sym (Q : CovArray p) : CovArray p := fun i j => (Q i j + Q j i)/2

theorem sym_gram (D : Rows m p) : sym (gram D) = gram D := by
  funext i j
  simp only [sym,gram,mul_comm (D _ j)]
  ring

def ranking (n : ℕ) (Q : CovArray p) (z : (CovArray p × ℝ) × ℝ) :=
  cdf n (sym (Q+z.1.1)) z.2 - z.1.2

def BlockRegular (n : ℕ) (Q : CovArray p) : Prop :=
  ∀ r,0 < r → ∀ I : Finset (Fin p), I.card ≤ order n p →
    ContDiffAt ℝ ∞ (fun z : (CovArray p × ℝ) × ℝ =>
      hits (localRows (sym (Q+z.1.1)) I).2 z.2 I) (0,r)

theorem smooth_rank_chart (sm : BlockRegular n Q) (rp : 0 < r) :
    ContDiffAt ℝ ∞ (ranking n Q) (0,r) := by
  unfold ranking cdf partialSum layer
  apply ContDiffAt.sub _ contDiffAt_fst.snd
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro I hi
  exact sm r rp I ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem smooth_level_at [NeZero m] (ctrl : Central n D q η T a)
    (sm : BlockRegular n (gram D)) :
    ContDiffAt ℝ ∞ (fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2) (gram D,a) := by
  let u := cut n D q a
  let F := ranking n (gram D)
  have idle : (fun r => F (0,r)) = cdfAt n D := by
    funext r
    simp only [F,ranking,Prod.fst_zero,Prod.snd_zero,add_zero,sym_gram,cdf_gram,sub_zero]
  have hf := smooth_rank_chart sm (ctrl.gate.qp.trans ctrl.interior)
  have up : 0 < fderiv ℝ F (0,u) (0,1) := by
    have line : HasDerivAt (fun r : ℝ => ((0:CovArray p × ℝ),r)) (0,1) u :=
      (hasDerivAt_const u (0:CovArray p × ℝ)).prodMk (hasDerivAt_id' u)
    have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
    change HasDerivAt (fun r => F (0,r)) (fderiv ℝ F (0,u) (0,1)) u at d
    rw [idle] at d
    have v := Tilt.slope_lower ctrl.gate ctrl.low ctrl.high d
    exact pos_of_mul_pos_right (ctrl.gate.qp.trans_le v)
      (Winner.inv_pos ctrl.gate.ep ctrl.gate.tp).le
  have atcut : F (0,u) = a := (congrFun idle u).trans ctrl.eq
  have mono : Monotone (fun r => F (0,r)) := by rw [idle];exact Tilt.cdf_mono n ctrl.gate.safeX
  have c := branch_smooth ctrl.interior atcut hf up mono
    (fun s h => (smooth_rank_chart sm (ctrl.gate.qp.trans_le h.1)).continuousAt)
  let e := (gram D,a)
  have sub : ContDiffAt ℝ ∞ (fun y => y-e) e := contDiffAt_id.sub contDiffAt_const
  have z : ContDiffAt ℝ ∞ (fun y => firstCross F y q a) (e-e) := by simpa
  have h : ContDiffAt ℝ ∞ (fun y => firstCross F (y-e) q a) e :=
    ContDiffAt.comp (g := fun y => firstCross F y q a) (f := fun y => y - e) e z sub
  refine h.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  unfold firstCross levelAt F ranking e
  simp only [Prod.fst_sub,Prod.snd_sub,show gram D+(y.1-gram D)=y.1 by abel]
  have id (r : ℚ) : (y.2 < cdf n (sym y.1) r) ↔
      a < cdf n (sym y.1) r - (y.2-a) := by constructor <;> intro <;> linarith
  simp only [id]

end Observed
end Cubic
end Osc
end HD44.Six
