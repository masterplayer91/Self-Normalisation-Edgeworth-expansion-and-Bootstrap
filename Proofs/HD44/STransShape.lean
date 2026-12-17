import HD44.SCommon
import HD44.STransEvent
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Counts.SparseRank
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly (Coord Arr Square Pair backward forward feature energy liftRow fixed)
open TrialPoly.Resolvent (precision)
open Winner (dot freq)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows p p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {x₀ : Slot p → ℝ} {diag : Bool}

theorem affine_moved_smooth (P : RowLaw p) (n : ℕ) :
    ContDiff ℝ ∞ (moved P n) :=
  (smooth_append P n).comp contDiff_fst

theorem affine_numer_smooth (P : RowLaw p) (n : ℕ) (diag : Bool) :
    ContDiff ℝ ∞ (numer P n diag) := by
  cases diag
  · exact (smooth_scatter P n).comp contDiff_fst.fst
  · exact affine_moved_smooth P n

theorem affine_moved_base (eq : scatter P n x₀ = gram D) (r : ℝ) :
    moved P n ((x₀,0),r) = gram D := by
  funext i j
  simp [moved,raw,append,eq]

theorem affine_numer_base (eq : scatter P n x₀ = gram D) (r : ℝ) (diag : Bool) :
    numer P n diag ((x₀,0),r) = gram D := by
  cases diag
  · exact eq
  · exact affine_moved_base eq r

theorem affine_diagonal_pos (eq : scatter P n x₀ = gram D) (sd : safe D)
    (r : ℝ) (i : Fin p) : 0 < moved P n ((x₀,0),r) i i := by
  rw [affine_moved_base eq,←Real.sqrt_pos,←norm_gram]
  exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd i))

theorem affine_scale_smooth (eq : scatter P n x₀ = gram D) (sd : safe D)
    (rp : 0 < r) (i : Fin p) :
    ContDiffAt ℝ ∞ (fun u => scale P n D r u i) ((x₀,0),r) := by
  have h := affine_diagonal_pos eq sd r i
  have sm := contDiff_pi.mp (contDiff_pi.mp (affine_moved_smooth P n) i) i
  exact contDiffAt_const.div (contDiffAt_snd.mul (sm.contDiffAt.sqrt h.ne'))
    (mul_ne_zero rp.ne' (sqrt_pos.mpr h).ne')

theorem affine_scale_one (eq : scatter P n x₀ = gram D) (sd : safe D)
    (rp : 0 < r) (i : Fin p) :
    scale P n D r ((x₀,0),r) i = 1 := by
  rw [scale,affine_moved_base eq,←norm_gram]
  exact div_self (mul_ne_zero rp.ne' (sd i))

theorem affine_nearby (eq : scatter P n x₀ = gram D) (sd : safe D) (rp : 0 < r) :
    ∀ᶠ u : Full p in 𝓝 ((x₀,0),r), ∀ i, 0 < moved P n u i i ∧ 0 < scale P n D r u i := by
  rw [Filter.eventually_all]
  intro i
  have sm := contDiff_pi.mp (contDiff_pi.mp (affine_moved_smooth P n) i) i
  exact (sm.continuous.continuousAt.eventually
    (lt_mem_nhds (affine_diagonal_pos eq sd r i))).and
    ((affine_scale_smooth eq sd rp i).continuousAt.eventually
      (lt_mem_nhds (by dsimp only; rw [affine_scale_one eq sd rp]; exact one_pos)))

theorem affine_numer_symm (P : RowLaw p) (n : ℕ) (diag : Bool) (u : Full p) (i j : Fin p) :
    numer P n diag u i j = numer P n diag u j i := by
  have he : raw P n u i j = raw P n u j i := by
    have h := congrFun (congrFun (sym_scatter P n u.1.1) i) j
    unfold sym at h
    unfold raw
    linarith
  cases diag
  · exact he
  · change moved P n u i j = moved P n u j i
    rw [moved,append,append,he]
    ring

end HD44.Six.Osc.Cubic.Observed.Canon
