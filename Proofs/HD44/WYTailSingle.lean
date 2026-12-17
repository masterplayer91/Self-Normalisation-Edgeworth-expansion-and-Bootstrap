import HD44.WYTailPoint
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

namespace Inversion

theorem integrated_frequency (cf : Continuous (Function.uncurry f)) (bd : Decay n A f)
    (H : ℝ) (E : Set (I → ℝ)) :
    |(∫ x in E, cut n H f x) - ∫ x in E, density f x| ≤
      exp ((A+8-H/2)*((I.card:ℝ)*Dsize n p)) := by
  have hi := Radial.radial_integrable n I
  have i := (hi.const_mul (exp ((A+(4-H/2))*((I.card:ℝ)*Dsize n p)))).integrableOn (s:=E)
  rw [abs_sub_comm,←Real.norm_eq_abs]
  have m := cut_meas n H cf
  have ii := (density_integrable cf bd).integrableOn (s:=E)
  refine (Symbol.compare_integrals ii m i ?_).trans ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact difference_bound cf bd H x
  rw [integral_const_mul]
  have b := (setIntegral_le_integral (s:=E) hi
    (Eventually.of_forall fun _ => exp_nonneg _)).trans (Radial.radial_integral n I)
  refine (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem integrated_space (bd : Decay n A f) (R : ℝ) (E : Set (I → ℝ)) :
    |∫ x in E \ innerBall n I R, density f x| ≤
      exp ((A+8-R/2)*((I.card:ℝ)*Dsize n p)) := by
  have hi := Radial.radial_integrable n I
  have i := (hi.const_mul (exp ((A+4)*((I.card:ℝ)*Dsize n p)))).integrableOn
    (s:=E \ innerBall n I R)
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i (Eventually.of_forall (density_bound bd))).trans ?_
  rw [integral_const_mul]
  have b := (setIntegral_mono_set (s:=E \ innerBall n I R)
    (t:=(innerBall n I R)ᶜ) hi.integrableOn
    (Eventually.of_forall fun _ => exp_nonneg _)
    (Eventually.of_forall fun _ h => h.2)).trans (Radial.radial_tail n I R)
  refine (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem truncation_single (cf : Continuous (Function.uncurry f)) (bd : Decay n A f)
    (E : Set (I → ℝ)) (r : 2*(A+8+G) ≤ R) (h : 2*(A+8+G) ≤ H) :
    |(∫ x in E ∩ innerBall n I R, cut n H f x) - ∫ x in E, density f x| ≤
      2 * exp (-G*((I.card:ℝ)*Dsize n p)) := by
  rw [←integral_inter_add_diff (ball_meas n I R)
    ((density_integrable cf bd).integrableOn (s:=E)),←sub_sub,two_mul]
  refine (abs_sub ..).trans (add_le_add
    ((integrated_frequency cf bd H _).trans ?_) ((integrated_space bd R E).trans ?_))
  · rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [h])
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb))
  · rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [r])
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb))

end Inversion
end HD44.Six.Counts.SparseRank.Tiles
