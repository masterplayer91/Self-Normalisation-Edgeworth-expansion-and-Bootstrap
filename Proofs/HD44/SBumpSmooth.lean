import HD44.SBumpMean
import HD44.STransShape
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar)
open TrialPoly.SBump
open TrialPoly (levelFloor level_pos location_lower)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p]
variable {q T r c : ℝ} {P : RowLaw p} {D : Rows p p} {x₀ : Slot p → ℝ}



theorem Hentry_smooth (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (rp : 0 < r) (q : ℝ) (diag : Bool) :
    ContDiffAt ℝ ∞ (Hentry P n D r q diag) ((x₀,0),r) := by
  have sd : safe D := fun i => (norm_pos nl i).ne'
  have ss := affine_scale_smooth eq sd rp
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_pi]
  intro j
  have sn := contDiff_pi.mp (contDiff_pi.mp (affine_numer_smooth P n diag) i) j
  exact (contDiffAt_const.mul
    (((sn.contDiffAt.mul (ss i)).mul (ss j)).sub contDiffAt_const)).div_const _

theorem Hentry_zero (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (rp : 0 < r) (q : ℝ) (diag : Bool) :
    Hentry P n D r q diag ((x₀,0),r) = 0 := by
  have sd : safe D := fun i => (norm_pos nl i).ne'
  funext i j
  simp [Hentry,bump,affine_numer_base eq,affine_scale_one eq sd rp]

theorem mentry_smooth (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (rp : 0 < r) (q : ℝ) (diag : Bool) :
    ContDiffAt ℝ ∞ (mentry P n D r q diag) ((x₀,0),r) := by
  have sd : safe D := fun i => (norm_pos nl i).ne'
  rw [contDiffAt_pi]
  intro i
  rw [Bump.mean_fact]
  exact (affine_scale_smooth eq sd rp i).mul (Bump.linearMean D q diag i).contDiff.contDiffAt

theorem mentry_zero (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (rp : 0 < r) (q : ℝ) (diag : Bool) :
    mentry P n D r q diag ((x₀,0),r) = 0 := by
  have sd : safe D := fun i => (norm_pos nl i).ne'
  funext i
  rw [mentry,center,affine_scale_one eq sd rp]
  simp

end HD44.Six.Osc.Cubic.Observed.Canon
