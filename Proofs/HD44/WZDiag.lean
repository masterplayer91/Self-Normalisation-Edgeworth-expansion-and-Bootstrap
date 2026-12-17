import HD44.WZDiagDensityFinal
import HD44.WZDiagEvent
import HD44.WBaseSumTail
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
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

namespace Diag

theorem translated_joint (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (i : Fin n) (h : ℝ) (u : I → Bool) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (fun z : (I → ℝ) × ℝ =>
        baseDensity Y I κ u (z.1 - offset Y q t I i h u z.2))
      ((volume.restrict E).prod (gaussianReal 0 1)) := by
  let m := offset Y q t I i h u
  have mf : Measurable (fun z : (I → ℝ) × ℝ => baseDensity Y I κ u (z.1 - m z.2)) :=
    (BaseSum.meas Y I κ u).comp (measurable_fst.sub ((offset_cont ..).measurable.comp measurable_snd))
  rw [integrable_prod_iff' mf.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun y => (base_shift mn kp law r cl io u (m y) me).1.integrableOn
  · refine Integrable.mono' (integrable_const (1:ℝ))
      (mf.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
    filter_upwards with y
    change ‖∫ x in E, ‖baseDensity Y I κ u (x-m y)‖‖ ≤ (1:ℝ)
    simp_rw [Real.norm_of_nonneg (baseDensity_nn ..)]
    rw [(base_shift mn kp law r cl io u (m y) me).2,Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

theorem mass (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (i : Fin n) (hn : 0 ≤ h) (u : I → Bool) (a : Vec p) :
    (∫ x in Uniform.Cubic.orthant I a,
      ((∫ v, diagWave Y q t I κ i h u x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re) =
    ∫ y : ℝ, (freq n).real {z | ∀ j : I, a j < selectSigns I u j *
      (∑ l,z l*trim Y l j)/√(n:ℝ) + offset Y q t I i h u y j} ∂gaussianReal 0 1 := by
  have me := Uniform.Cubic.orthant_meas I a
  simp_rw [density mn kp law r cl io q t i hn u]
  rw [integral_integral_swap (translated_joint mn kp law r cl io q t i h u me)]
  apply integral_congr_ae
  filter_upwards with y
  rw [(base_shift mn kp law r cl io u _ me).2]
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,Pi.add_apply,Gauss.projection]

end Diag

/-- The one-row variance perturbation is represented at the original
canonical tilt. This identity holds for every nonnegative perturbation. -/
theorem diag_inversion (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (qn : 0 ≤ q) (t : ℝ) (i : Fin n) (hn : 0 ≤ h) :
    diagNode (trim Y) q t i h I =
      fullMass I (boundAt (trim Y) q t) (diagWave Y q t I κ i h) := by
  rw [diag_event mn kp law r cl io qn t i hn,fullMass]
  exact sum_congr rfl fun u _ => (Diag.mass mn kp law r cl io q t i hn u _).symm

end HD44.Six.Counts.SparseRank.Tiles
