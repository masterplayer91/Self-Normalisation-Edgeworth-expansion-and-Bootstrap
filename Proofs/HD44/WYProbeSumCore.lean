import HD44.WYProbeSumLinear
import HD44.WYProbe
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


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

open GaussianPair
namespace Inversion

/-- Each of the three families is integrable before and after Fourier
inversion. This allows both integrals to commute with the finite sums. -/
theorem fullCorrection_of_decay (q t r : ℝ)
    (b4 : ∀ i u, Decay n A (wave4 Y q t I κ i u))
    (b33 : ∀ i j u, Decay n A (wave33 Y q t I κ i j u))
    (b22 : ∀ i u, Decay n A (wave22 Y q t I κ i u)) :
    fullCorrection Y q t r I κ =
      r * (∑ i, fullMass I (boundAt (trim Y) q t) (wave4 Y q t I κ i)) +
      (1/2) * (∑ i, ∑ j, fullMass I (boundAt (trim Y) q t) (wave33 Y q t I κ i j)) -
        ∑ i, fullMass I (boundAt (trim Y) q t) (wave22 Y q t I κ i) := by
  let z := boundAt (trim Y) q t
  let E := Uniform.Cubic.orthant I z
  have c4 := wave4_cont Y q t I κ
  have c33 := wave33_cont Y q t I κ
  have c22 := wave22_cont Y q t I κ
  refine sum_rows (F:=fun u => ∫ x in E, density (correctionWave Y q t r I κ u) x)
    (f:=fun i u => ∫ x in E, density (wave4 Y q t I κ i u) x)
    (g:=fun i j u => ∫ x in E, density (wave33 Y q t I κ i j u) x)
    (h:=fun i u => ∫ x in E, density (wave22 Y q t I κ i u) x) r ?_
  intro u
  refine integral_rows r
    (fun i => (density_integrable (c4 i u) (b4 i u)).integrableOn)
    (fun i j => (density_integrable (c33 i j u) (b33 i j u)).integrableOn)
    (fun i => (density_integrable (c22 i u) (b22 i u)).integrableOn) ?_
  intro x
  unfold density
  rw [integral_rows (r:ℂ)
    (fun i => frequency_integrable (c4 i u) (b4 i u) x)
    (fun i j => frequency_integrable (c33 i j u) (b33 i j u) x)
    (fun i => frequency_integrable (c22 i u) (b22 i u) x)
    (correctionWave_rows Y q t r I κ u x)]
  exact real_rows I.card r _ _ _

end Inversion
end HD44.Six.Counts.SparseRank.Tiles
