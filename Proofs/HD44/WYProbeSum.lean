import HD44.WYProbeSumCore
import HD44.WYProbeGrowth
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

theorem fullCorrection_rows (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (law : Laws P M κ K b ρ) (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y))
    (reg : Correction.Regular P M Y) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (size : (I.card:ℝ) ≤ Dsize n p) (q t r : ℝ) :
    fullCorrection Y q t r I κ =
      r * (∑ i, fullMass I (boundAt (trim Y) q t) (wave4 Y q t I κ i)) +
      (1/2) * (∑ i, ∑ j, fullMass I (boundAt (trim Y) q t) (wave33 Y q t I κ i j)) -
        ∑ i, fullMass I (boundAt (trim Y) q t) (wave22 Y q t I κ i) := by
  obtain ⟨A,b4,b33,b22⟩ := probe_decay mn kp kn law rg cl reg ne io size q t
  exact Inversion.fullCorrection_of_decay q t r b4 b33 b22

/-- The remaining identifications can be made one row or ordered row
pair at a time, including the diagonal ordered pairs. -/
theorem fullCorrection_eq (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (law : Laws P M κ K b ρ) (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y))
    (reg : Correction.Regular P M Y) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (size : (I.card:ℝ) ≤ Dsize n p) (r : ℝ)
    (h4 : ∀ i, fullMass I (boundAt (trim Y) q t) (wave4 Y q t I κ i) =
      Tilt.d4 n q t (trim Y) (trim Y i) I)
    (h33 : ∀ i j, fullMass I (boundAt (trim Y) q t) (wave33 Y q t I κ i j) =
      Tilt.d33 n q t (trim Y) (trim Y i) (trim Y j) I)
    (h22 : ∀ i, fullMass I (boundAt (trim Y) q t) (wave22 Y q t I κ i) =
      Tilt.d22 (trim Y) q t i I) :
    fullCorrection Y q t r I κ = Tilt.fittedDeriv Y q t r I := by
  rw [fullCorrection_rows mn kp kn law rg cl reg ne io size, Tilt.fittedDeriv]
  simp only [h4,h33,h22]
end HD44.Six.Counts.SparseRank.Tiles
