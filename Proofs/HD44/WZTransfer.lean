import HD44.WZTransferGood
import HD44.WZShift
import HD44.WZDiag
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

theorem transfer4 (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t)
    (i : Fin n) :
    (fun k => fullMass I (boundAt (trim Y) q t) (quot4 Y q t I κ i (mesh k))) =ᶠ[atTop]
      fun k => delta4 (fun s => probe n q t (trim Y) (trim Y i) 0 s 0 I) (mesh k) := by
  have good (s : ℝ) :
      ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (probeWave Y q t I κ i i (s*h) 0) := by
    simpa only [zero_mul] using probe_good mn kp law rg cl io ne cen i i s 0
  filter_upwards [StencilMass.all4 (P:=fun s => GoodMass n (probeWave Y q t I κ i i s 0))
    good] with k hk
  simp_rw [probe_full_zero mn kp law rg cl io cen.gate.qp.le]
  exact mass4 n (fun s => probeWave Y q t I κ i i s 0) _ (mesh k) hk

theorem transfer33 (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t)
    (i l : Fin n) :
    (fun k => fullMass I (boundAt (trim Y) q t) (quot33 Y q t I κ i l (mesh k))) =ᶠ[atTop]
      fun k => delta33 (fun s w =>
        probe n q t (trim Y) (trim Y i) (trim Y l) s w I) (mesh k) := by
  filter_upwards [StencilMass.all33 (P:=fun s w => GoodMass n (probeWave Y q t I κ i l s w))
    (probe_good mn kp law rg cl io ne cen i l)] with k hk
  simp_rw [probe_full mn kp law rg cl io cen.gate.qp.le]
  exact mass33 n (probeWave Y q t I κ i l) _ (mesh k) hk

theorem transfer22 (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (cen : Tilt.Central n (trim Y) q η T t)
    (i : Fin n) :
    (fun k => fullMass I (boundAt (trim Y) q t) (quot22 Y q t I κ i (mesh k))) =ᶠ[atTop]
      fun k => diagDelta (trim Y) q t i k I := by
  filter_upwards [cen.guard i,StencilMass.all22 (P:=fun s => GoodMass n (diagWave Y q t I κ i s))
    (diag_good mn kp law rg cl io ne cen i)] with k guard hk
  have hp := (mesh_pos k).le
  simp only [diagDelta,if_pos guard]
  rw [diag_inversion mn kp law rg cl io cen.gate.qp.le t i
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp),
    diag_inversion mn kp law rg cl io cen.gate.qp.le t i hp,
    diag_inversion mn kp law rg cl io cen.gate.qp.le t i le_rfl]
  exact mass22 n (diagWave Y q t I κ i) _ (mesh k) hk
end HD44.Six.Counts.SparseRank.Tiles
