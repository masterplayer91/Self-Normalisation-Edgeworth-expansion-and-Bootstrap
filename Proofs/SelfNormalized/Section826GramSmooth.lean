import SelfNormalized.Section826GramCube
import UniformCentralTaylor
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open scoped ContDiff
open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalCube (factorRadius radiusCDF gaussian_cube_level radiusCDF_lip)
open SelfNormalized.EmpiricalGaussian (spectrum)

/-- A single extension in all scatter entries and the rank level. The extension
does not differentiate a covariance square root. -/
def widthChart (j : Fin p) (u : Entries p × ℝ) : ℝ :=
  scatterRadius p u * √(u.1 j j)

theorem widthChart_smooth {u : Entries p × ℝ} {r : ℕ} (j : Fin p)
    (sm : ContDiffAt ℝ r (scatterRadius p) u) (pos : 0 < u.1 j j) :
    ContDiffAt ℝ r (widthChart j) u := by
  have en : ContDiff ℝ r (fun w : Entries p × ℝ => w.1 j j) :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin p → ℝ) j).comp contDiff_fst)
  exact sm.mul (en.contDiffAt.sqrt pos.ne')

theorem sample_rankFactor_gram (y : Rows n p) (pos : ∀ i, 0 < sampleScatter y i i) :
    rankFactor (sampleScatter y) * (rankFactor (sampleScatter y)).transpose =
      scaleScatter (sampleScatter y) := by
  exact rankFactor_gram (fun ⟨j,h⟩ => (Real.sqrt_pos.mpr (pos j)).ne' h) (scaleScatter_psd y)

/-- The actual rectangle widths are values of a smooth function of the
joint scatter and level at every nonsingular design. -/
theorem movingWidth_chart [NeZero p] (y : Rows n p) (j : Fin p) (r : ℕ) (rp : 1 ≤ r)
    {κ K b : ℝ} (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (bu : b < 1)
    (pos : ∀ i, 0 < sampleScatter y i i)
    (sp : spectrum (scaleScatter (sampleScatter y)) κ K) :
    let u : Entries p × ℝ := (scatterEntry y, b)
    ContDiffAt ℝ r (widthChart j) u ∧
    widthChart j u = movingWidth (sampleScatter y) b j := by
  cases p with
  | zero => exact Fin.elim0 j
  | succ p =>
    intro u
    have fac := sample_rankFactor_gram y pos
    have spec := fac.symm ▸ sp
    obtain ⟨sm,eq⟩ := scatter_smooth_gaussian p r rp (rankFactor (sampleScatter y))
      (scatterEntry y) pos fac kp Kp (sub_pos.mpr bu) bp (by linarith) spec
    exact ⟨widthChart_smooth j sm (pos j), congrArg (fun t => t * √(u.1 j j)) eq⟩

/-- A quantitative lower bound for width growth with rank, valid also at
singular scatter and on the identity fallback branch. -/
theorem movingWidth_growth [NeZero p] (y : Rows n p) (j : Fin p) {a b : ℝ}
    (ap : 0 < a) (ab : a ≤ b) (bu : b < 1) :
    (b-a) * columnNorm y j ≤ 4*p * (movingWidth (sampleScatter y) b j -
      movingWidth (sampleScatter y) a j) := by
  let A := rankFactor (sampleScatter y)
  have diag : ∀ i, (A * A.transpose) i i = 1 := rankFactor_diag y
  obtain ⟨_,an,_,ae⟩ := gaussian_cube_level A diag (sub_pos.mpr bu) ap (by linarith)
  obtain ⟨_,bn,_,be⟩ := gaussian_cube_level A diag (sub_pos.mpr bu) (ap.trans_le ab) (by linarith)
  have ord : factorRadius A a ≤ factorRadius A b :=
    (radiusCDF_le_iff A diag (ap.trans_le ab) bu an).mp (ae.trans_le ab)
  have bd := radiusCDF_lip A diag (factorRadius A a) (factorRadius A b)
  rw [be,ae,abs_of_nonneg (sub_nonneg.mpr ab),abs_of_nonneg (sub_nonneg.mpr ord)] at bd
  rw [movingWidth, movingWidth, sampleScatter_diag, ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bd (Real.sqrt_nonneg _)

#print axioms movingWidth_chart
#print axioms movingWidth_growth
end SelfNormalized.TwoRunBounds
end
