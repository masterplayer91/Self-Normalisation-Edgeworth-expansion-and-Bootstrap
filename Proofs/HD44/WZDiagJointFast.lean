import HD44.WZDiagMgfInt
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
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

namespace Diag
attribute [local irreducible] gaussianWave canonicalTilt gaussEnvelope offset amp

theorem integrand_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (i : Fin n) (h : ℝ) (u : I → Bool) (x : I → ℝ) :
    Continuous (Function.uncurry (integrand Y q t I κ i h u x)) := by
  let θ := canonicalTilt Y I (selectSigns I u) κ x
  let m := offset Y q t I i h u
  have mg : Continuous (gaussianWave Y I κ u x) :=
    (gaussianWave_cont Y I κ u).comp ((show Continuous (fun _ : I → ℝ => x) from continuous_const).prodMk continuous_id)
  have mm := offset_cont Y q t I i h u
  have cm (j : I) : Continuous (fun z : (I → ℝ) × ℝ => m z.2 j) :=
      (continuous_apply j).comp (mm.comp continuous_snd)
  have c1 : Continuous (fun z : (I → ℝ) × ℝ => ∑ j : I, θ j * m z.2 j) :=
      continuous_finset_sum _ (fun j _ => continuous_const.mul (cm j))
  have c2 : Continuous (fun z : (I → ℝ) × ℝ => ∑ j : I, z.1 j * m z.2 j) :=
      continuous_finset_sum _ (fun j _ =>
        ((continuous_apply j).comp continuous_fst).mul (cm j))
  exact (mg.comp continuous_fst).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp c1).add
        ((Complex.continuous_ofReal.comp c2).mul (show Continuous (fun _ : (I → ℝ) × ℝ => Complex.I) from continuous_const))))

theorem joint (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (i : Fin n) (h : ℝ) (u : I → Bool) (x : I → ℝ) :
    Integrable (Function.uncurry (integrand Y q t I κ i h u x))
      (volume.prod (gaussianReal 0 1)) := by
  have ht := (canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x).1
  have iy := mgf_integrable ht Y q t i h u
  have iv := (base_freq_integrable mn kp law r cl io u).const_mul (gaussEnvelope Y I κ u x)
  have mc := integrand_cont Y q t I κ i h u x
  refine Integrable.mono' (iv.mul_prod iy) mc.measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => (integral_norm Y q t I κ i h u x z.1 z.2).le

end Diag
end HD44.Six.Counts.SparseRank.Tiles
