import HD44.WXGaussianMassLinear
import HD44.WXGaussian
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


open GaussianPair

/-- On the validated chart, subtracting the reference normal leaves precisely
the Gaussian-weighted correction polynomial. -/
theorem gaussian_correction (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (ν : ProbabilityMeasure ℝ) (R H : ℝ) :
    symbolMass n I (boundAt (trim Y) q t) R H (modelWave Y q t ν I κ) -
      baseMass Y q t I κ R H = gaussianCorrection Y q t (Wild45.raw ν 4) I κ R H := by
  rw [← gaussianWave_mass, Symbol.mass_sub n _ R H (modelWave_cont Y q t ν I κ)
    (gaussianWave_cont Y I κ), gaussianCorrection]
  congr 1
  funext u x v
  rw [modelWave_eq mn kp law rg cl io, mul_sub, mul_one]
end HD44.Six.Counts.SparseRank.Tiles
