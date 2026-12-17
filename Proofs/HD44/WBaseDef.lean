import HD44.WPoint
import HD44.WGauss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}

/-- The leading Gaussian term, retaining the Fourier integral of its
quadratic exponent so the frequency cutoff can be removed separately. -/
def baseDensity (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  gaussEnvelope Y I κ u x *
    (∫ v : I → ℝ, exp (-(∑ l, (∑ j : I, (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2))
      / (2*Real.pi)^I.card

theorem baseDensity_nn (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x : I → ℝ) :
    0 ≤ baseDensity Y I κ u x :=
  div_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)) (by positivity)

end HD44.Six.Counts.SparseRank.Tiles
