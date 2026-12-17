import HD44.WXGaussianMassLinear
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

/-- Inversion over the full joint spatial and frequency domain. -/
def fullMass (I : Finset (Fin p)) (z : Vec p)
    (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ) :=
  ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z,
    ((∫ v, jet u x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re

namespace Inversion

def density (f : (I → ℝ) → (I → ℝ) → ℂ) (x : I → ℝ) :=
  ((∫ v, f x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re

def cut (n : ℕ) (H : ℝ) (f : (I → ℝ) → (I → ℝ) → ℂ) (x : I → ℝ) :=
  ((∫ v in innerBall n I H, f x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re

def Decay (n : ℕ) (A : ℝ) (f : (I → ℝ) → (I → ℝ) → ℂ) :=
  ∀ x v, ‖f x v‖ ≤ exp (A*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x -
    √(I.card:ℝ)*√(Dsize n p)*len I v)

theorem normalized_re (k : ℕ) (z : ℂ) :
    |(z / ((2*Real.pi:ℝ):ℂ)^k).re| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [Real.two_le_pi]))

theorem density_meas (cf : Continuous (Function.uncurry f)) : Measurable (density f) :=
  Complex.continuous_re.measurable.comp
    ((cf.measurable.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.div_const _)

theorem cut_meas (n : ℕ) (H : ℝ) (cf : Continuous (Function.uncurry f)) :
    Measurable (cut n H f) :=
  Complex.continuous_re.measurable.comp
    ((cf.measurable.stronglyMeasurable.integral_prod_right'
      (ν:=volume.restrict (innerBall n I H))).measurable.div_const _)

theorem decay_split (bd : Decay n A f) (x v : I → ℝ) :
    ‖f x v‖ ≤ (exp (A*((I.card:ℝ)*Dsize n p)) *
      exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I v) := by
  refine (bd x v).trans_eq ?_
  rw [←exp_add,←exp_add]
  congr 1
  ring

theorem difference_re (n : ℕ) (H : ℝ) (x : I → ℝ) (hi : Integrable (f x)) :
    |cut n H f x - density f x| ≤ ‖∫ v in (innerBall n I H)ᶜ, f x v‖ := by
  rw [abs_sub_comm,density,cut,←Complex.sub_re,←sub_div,
    ←integral_add_compl (s:=innerBall n I H) (ball_meas n I H) hi,add_sub_cancel_left]
  exact normalized_re _ _

end Inversion
end HD44.Six.Counts.SparseRank.Tiles
