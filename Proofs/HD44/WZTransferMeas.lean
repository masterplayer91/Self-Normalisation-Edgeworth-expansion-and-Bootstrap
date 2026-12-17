import HD44.WXGaussian
import HD44.WZQuotDef
import HD44.WZMassStencils
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {h k : ℝ}
open GaussianPair

theorem probeWave_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (h k : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (probeWave Y q t I κ i l h k u)) := by
  have ct := (canonicalTilt Y I (selectSigns I u) κ).continuous
  unfold Function.uncurry probeWave
  apply Continuous.mul (gaussianWave_cont ..)
  apply Complex.continuous_exp.comp
  unfold Uniform.Cubic.pair
  fun_prop

theorem diagWave_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (diagWave Y q t I κ i h u)) := by
  have ct := (canonicalTilt Y I (selectSigns I u) κ).continuous
  have ca := (continuous_apply i).comp (amp_cont Y I (selectSigns I u) ct)
  unfold Function.uncurry diagWave
  apply Continuous.mul (gaussianWave_cont ..)
  apply Complex.continuous_exp.comp
  apply Continuous.add
  · exact (continuous_const.mul (ca.pow 2)).div_const _
  unfold chartExp Uniform.Cubic.pair
  fun_prop

theorem quot4_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (quot4 Y q t I κ i h u)) := by
  unfold Function.uncurry quot4
  simp_rw [StencilMass.four]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (probeWave_cont ..))

theorem quot33_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (quot33 Y q t I κ i l h u)) := by
  unfold Function.uncurry quot33
  simp_rw [StencilMass.paired]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (probeWave_cont ..))

theorem quot22_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (h : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (quot22 Y q t I κ i h u)) := by
  unfold Function.uncurry quot22
  simp_rw [StencilMass.two]
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (diagWave_cont ..))
end HD44.Six.Counts.SparseRank.Tiles
