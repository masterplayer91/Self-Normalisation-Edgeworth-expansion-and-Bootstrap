import HD44.WZDiagJointFast
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir)
open Winner (freq)
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

namespace Diag

attribute [local irreducible] gaussianWave canonicalTilt gaussEnvelope offset amp
/-- Fubini at fixed spatial point. The modulus of the integrand separates
into a Gaussian in frequency and a one-dimensional exponential moment. -/
theorem density (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (i : Fin n) (hn : 0 ≤ h) (u : I → Bool) (x : I → ℝ) :
    ((∫ v, diagWave Y q t I κ i h u x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re =
      ∫ y, baseDensity Y I κ u (x - offset Y q t I i h u y) ∂gaussianReal 0 1 := by
  have ht := (canonicalTilt_spec mn kp law r cl io (fun j _ => select_abs I u j) x).1
  simp_rw [←fun v => integrate_row Y q t I κ i hn u x v ht]
  rw [integral_integral_swap (joint mn kp law r cl io q t i h u x),←integral_div]
  unfold integrand
  dsimp only
  simp_rw [wave_shift mn kp law r cl io u]
  rw [integral_complex_ofReal,Complex.ofReal_re]

end Diag
end HD44.Six.Counts.SparseRank.Tiles
