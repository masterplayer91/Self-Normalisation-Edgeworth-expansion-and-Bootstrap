import HD44.WXGaussianDef
import HD44.WXMass
import HD44.WSmall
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

/-- The nonconstant part of the fitted polynomial under its signed Gaussian weight. -/
def gaussianCorrection (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ R H : ℝ) :=
  symbolMass n I (boundAt (trim Y) q t) R H
    (fun u x v => gaussianWave Y I κ u x v * (polyWave Y q t r I κ u x v - 1))

namespace Symbol
variable {f g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

theorem continuous_space_int (n : ℕ) [NeZero n] (z : Vec p) (R H : ℝ)
    (cf : ∀ u, Continuous (Function.uncurry (f u))) (u : I → Bool) :
    IntegrableOn (fun x => ((∫ v in innerBall n I H, f u x v) /
      ((2*Real.pi:ℝ):ℂ)^I.card).re) (Uniform.Cubic.orthant I z ∩ innerBall n I R) := by
  have c := continuous_parametric_integral_of_continuous (μ:=volume)
    (cf u) (Inner.compact_ball n I H)
  apply IntegrableOn.mono_set _ Set.inter_subset_right
  exact (Complex.continuous_re.comp (c.div_const _)).continuousOn.integrableOn_compact
    (Inner.compact_ball n I R)

theorem continuous_frequency_int (n : ℕ) [NeZero n] (H : ℝ)
    (cf : ∀ u, Continuous (Function.uncurry (f u))) (u : I → Bool) (x : I → ℝ) :
    IntegrableOn (f u x) (innerBall n I H) := by
  have c : Continuous (f u x) := (cf u).comp (continuous_const.prodMk continuous_id)
  exact c.continuousOn.integrableOn_compact (Inner.compact_ball n I H)

theorem mass_sub (n : ℕ) [NeZero n] (z : Vec p) (R H : ℝ)
    (cf : ∀ u, Continuous (Function.uncurry (f u)))
    (cg : ∀ u, Continuous (Function.uncurry (g u))) :
    symbolMass n I z R H f - symbolMass n I z R H g =
      symbolMass n I z R H (fun u x v => f u x v - g u x v) := by
  unfold symbolMass
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rw [← integral_sub (continuous_space_int n z R H cf u) (continuous_space_int n z R H cg u)]
  apply integral_congr_ae
  filter_upwards with x
  rw [←Complex.sub_re,←sub_div,← integral_sub (continuous_frequency_int n H cf u x)
    (continuous_frequency_int n H cg u x)]

end Symbol

theorem gaussianWave_mass (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ R H : ℝ) :
    symbolMass n I (boundAt (trim Y) q t) R H (gaussianWave Y I κ) = baseMass Y q t I κ R H := by
  unfold symbolMass baseMass
  apply sum_congr rfl
  intro u _
  apply integral_congr_ae
  filter_upwards with x
  unfold gaussianWave truncBase
  rw [integral_const_mul,integral_complex_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]
end HD44.Six.Counts.SparseRank.Tiles
