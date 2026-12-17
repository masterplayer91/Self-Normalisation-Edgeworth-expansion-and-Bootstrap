import HD44.WZShiftEvent
import HD44.WZInversion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}

/-- Exact Fourier inversion for the two appended rows. Even the empty
rational crossing set gives a valid signed decomposition at cutoff zero. -/
theorem probe_full (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (qn : 0 ≤ q) (i l : Fin n) (h k t : ℝ) :
    probe n q t (trim Y) (trim Y i) (trim Y l) h k I =
      fullMass I (boundAt (trim Y) q t) (probeWave Y q t I κ i l h k) := by
  rw [probe_decompose Y qn,fullMass]
  apply sum_congr rfl
  intro u _
  exact (wave_shift_orthant mn kp law rg cl io u (probeShift Y q t I i l h k u)
    (boundAt (trim Y) q t)).symm

theorem probe_full_zero (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (qn : 0 ≤ q) (i : Fin n) (h t : ℝ) :
    probe n q t (trim Y) (trim Y i) 0 h 0 I =
      fullMass I (boundAt (trim Y) q t) (probeWave Y q t I κ i i h 0) := by
  rw [probe_right_zero Y q t i i h]
  exact probe_full mn kp law rg cl io qn i i h 0 t

end HD44.Six.Counts.SparseRank.Tiles
