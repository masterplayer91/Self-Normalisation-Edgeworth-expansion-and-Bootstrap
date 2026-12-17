import HD44.WYTailDef
import HD44.WYTails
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

theorem frequency_integrable (cf : Continuous (Function.uncurry f)) (bd : Decay n A f)
    (x : I → ℝ) : Integrable (f x) := by
  have c : Continuous (f x) := cf.comp (continuous_const.prodMk continuous_id)
  exact Integrable.mono' ((Radial.radial_integrable n I).const_mul
    (exp (A*((I.card:ℝ)*Dsize n p)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)))
    c.aestronglyMeasurable (Eventually.of_forall (decay_split bd x))

theorem frequency_bound (bd : Decay n A f) (x : I → ℝ)
    {E : Set (I → ℝ)} (hb : (∫ v in E, exp (-√(I.card:ℝ)*√(Dsize n p)*len I v)) ≤
      exp (B*((I.card:ℝ)*Dsize n p))) :
    ‖∫ v in E, f x v‖ ≤ exp ((A+B)*((I.card:ℝ)*Dsize n p)) *
        exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) := by
  have i := ((Radial.radial_integrable n I).const_mul
    (exp (A*((I.card:ℝ)*Dsize n p)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I x))).integrableOn
    (s:=E)
  refine (norm_integral_le_of_norm_le i (Eventually.of_forall (decay_split bd x))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [add_mul,exp_add]
  ring

theorem density_bound (bd : Decay n A f) (x : I → ℝ) :
    |density f x| ≤ exp ((A+4)*((I.card:ℝ)*Dsize n p)) *
        exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) := by
  refine (normalized_re I.card _).trans ?_
  simpa only [setIntegral_univ] using
    (frequency_bound bd x (E:=Set.univ) (B:=4) (by
      rw [setIntegral_univ]; exact Radial.radial_integral n I))

theorem density_integrable (cf : Continuous (Function.uncurry f)) (bd : Decay n A f) :
    Integrable (density f) :=
  Integrable.mono' ((Radial.radial_integrable n I).const_mul
    (exp ((A+4)*((I.card:ℝ)*Dsize n p)))) (density_meas cf).aestronglyMeasurable
    (Eventually.of_forall (density_bound bd))

theorem difference_bound (cf : Continuous (Function.uncurry f)) (bd : Decay n A f)
    (H : ℝ) (x : I → ℝ) :
    |cut n H f x - density f x| ≤ exp ((A+(4-H/2))*((I.card:ℝ)*Dsize n p)) *
        exp (-√(I.card:ℝ)*√(Dsize n p)*len I x) :=
  (difference_re n H x (frequency_integrable cf bd x)).trans
    (frequency_bound bd x (Radial.radial_tail n I H))

end Inversion
end HD44.Six.Counts.SparseRank.Tiles
