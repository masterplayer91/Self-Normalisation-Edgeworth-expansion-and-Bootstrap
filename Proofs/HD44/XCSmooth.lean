import HD44.XCDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


theorem smooth_cov (n : ℕ) (F : Mat p) : ContDiff ℝ ∞ (cov n F) := by
  unfold cov
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  exact contDiff_const.add (((contDiff_apply ℝ ℝ (i,j)).add (contDiff_apply ℝ ℝ (j,i))).div_const _)

theorem sym_cov (n : ℕ) (F : Mat p) (d : Arr p) : sym (cov n F d) = cov n F d := by
  funext i j
  simp only [sym,cov,gram,mul_comm (rowsOf F _ j)]
  ring

theorem chart_smooth (cen : Tilt.Central n (rowsOf F) q η T t) (j : Fin p) :
    ContDiffAt ℝ ∞ (chart n F q t j) 0 := by
  have diag : 0 < cov n F 0 j j := by
    rw [cov_zero,←Real.sqrt_pos,←norm_gram]
    exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (cen.gate.safeX j))
  have s := smooth_cov n F
  have sj := (contDiff_pi.mp (contDiff_pi.mp s j) j).contDiffAt (x:=(0:Arr p))
  let f := fun x => (cov n F x,t)
  let r := fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2
  have e : ContDiffAt ℝ ∞ r (f 0) := by
    dsimp [f]; rw [cov_zero]; exact smooth_level_at cen (block_regular cen.gate.safeX cen.reg)
  have d := e.comp 0 (show ContDiffAt ℝ ∞ f 0 from s.contDiffAt.prodMk contDiffAt_const)
  unfold chart
  apply ContDiffAt.mul (sj.sqrt diag.ne')
  simpa only [Function.comp_def,f,r,sym_cov] using d

end HD44.Six.Counts.SparseRank.Pop
