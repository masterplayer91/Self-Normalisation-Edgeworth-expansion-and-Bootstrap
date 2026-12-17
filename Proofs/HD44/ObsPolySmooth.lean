import HD44.ObsPolyJoint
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

variable {x₀ : Slot p → ℝ}


theorem smooth_tally {F : (Slot p → ℝ) → Counts.Sheet p}
    (hf : ∀ I : Finset (Fin p),I.card ≤ order n p → ContDiffAt ℝ ∞ (fun x => F x I) x₀) :
    ContDiffAt ℝ ∞ (fun x => tally n (F x)) x₀ := by
  unfold tally partialSum layer
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro I hi
  exact hf I ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem smooth_correction [NeZero m] (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D)) :
    ContDiffAt ℝ ∞ (correctionAt P n q a) x₀ := by
  have h (I : Finset (Fin p)) (hi : I.card ≤ order n p) (vs : List (Params p)) :
      ContDiffAt ℝ ∞ (fun x => Steps.jet vs (responseAt n (scatter P n x) q a I) 0) x₀ :=
    smooth_partial (joint_response eq ctrl sm ev hi) vs
  unfold correctionAt
  apply ContDiffAt.add
  · apply smooth_tally
    intro I hi
    simp only [fourSheet,truncateAt,hi,if_true]
    apply ContDiffAt.sum
    intro t _
    exact ((h I hi _).div_const _).mul ((smooth_add P n _).contDiffAt.div_const _)
  · apply smooth_tally
    intro I hi
    simp only [pairedSheet,truncateAt,hi,if_true]
    apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.sum
    intro t _
    exact ((h I hi _).div_const _).mul (((smooth_add P n _).contDiffAt.mul
      (smooth_add P n _).contDiffAt).div_const _)

theorem smooth_face [NeZero m] (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D))
    (ctrl' : Central n D q η T (a-correctionAt P n q a x₀)) (j : Fin p) :
    ContDiffAt ℝ ∞ (movingFace P n q a j) x₀ := by
  have diag : 0 < scatter P n x₀ j j := by
    rw [eq,←Real.sqrt_pos,←norm_gram]
    exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (ctrl.gate.safeX j))
  have s := smooth_scatter P n
  have sj := (contDiff_pi.mp (contDiff_pi.mp s j) j).contDiffAt (x:=x₀)
  have h := smooth_correction eq ctrl sm ev
  let f := fun x => (scatter P n x,a-correctionAt P n q a x)
  let r := fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2
  have e : ContDiffAt ℝ ∞ r (f x₀) := by
    dsimp [f]; rw [eq]; exact smooth_level_at ctrl' sm
  have d := e.comp x₀ (show ContDiffAt ℝ ∞ f x₀ from s.contDiffAt.prodMk (contDiffAt_const.sub h))
  unfold movingFace
  apply ContDiffAt.mul ((sj.sqrt diag.ne').div_const _)
  simpa only [Function.comp_def,f,r,sym_scatter] using d


end Observed
end Cubic
end Osc
end HD44.Six
