import HD44.WZTransferNodes
import HD44.WZSlack
import HD44.WZInputs
import HD44.WZTame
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

/-- Along each fixed parameter direction the joint Fourier majorant holds
in a punctured neighborhood of zero. This is sufficient for every mesh. -/
theorem probe_good (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t)
    (i l : Fin n) (s w : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (probeWave Y q t I κ i l (s*h) (w*h)) := by
  obtain ⟨ε,ep,ha⟩ := gaussian_slack mn kp law rg cl io ne
  obtain ⟨A,ba⟩ := ha 1
  have small (u : I → Bool) := (probe_small kp cen I u i l s w).exponential ep
  filter_upwards [eventually_all.mpr small] with h hh
  refine ⟨fun u => (probeWave_cont ..).measurable,A,?_⟩
  intro u x v
  rw [probeWave_exp]
  exact ba u (fun x v => Complex.exp (probeArg Y q t I κ i l (s*h) (w*h) u (x,v)))
    (fun x v => hh u (x,v)) x v

/-- The diagonal perturbation is quadratic in the Gaussian amplitude.
Only the local bound is used, since global joint decay need not persist
for large positive variance shifts. -/
theorem diag_good (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t)
    (i : Fin n) (s : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (diagWave Y q t I κ i (s*h)) := by
  obtain ⟨ε,ep,ha⟩ := gaussian_slack mn kp law rg cl io ne
  obtain ⟨A,ba⟩ := ha 1
  have small (u : I → Bool) := (diag_small kp cen I u i s).exponential ep
  filter_upwards [eventually_all.mpr small] with h hh
  refine ⟨fun u => (diagWave_cont ..).measurable,A,?_⟩
  intro u x v
  exact ba u (fun x v => Complex.exp (diagArg Y q t I κ i (s*h) u (x,v)))
    (fun x v => hh u (x,v)) x v
end HD44.Six.Counts.SparseRank.Tiles
