import HD44.StripBand
import HD44.Deficit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

theorem wave_diff (a b : ℝ) : ‖wave a - wave b‖ ≤ 2*|a-b| := by
  rcases le_total |a-b| 1 with h|h
  · have l : wave a - wave b = (wave (a-b) - 1)*wave b := by
      rw [sub_mul,one_mul,wave,wave,wave,←Complex.exp_add]
      congr 2;push_cast;ring
    rw [l,norm_mul,wave_norm,mul_one]
    have k : ‖((a-b:ℝ):ℂ)*Complex.I‖ = |a-b| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (k.le.trans h)).trans (by rw [k])
  apply (norm_sub_le _ _).trans
  rw [wave_norm,wave_norm];linarith

theorem wave_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (m : Measurable f) : Integrable (fun x => wave (f x)) μ :=
  complex_bdd (C:=1) (by unfold wave;fun_prop) (fun _ => (wave_norm _).le)

theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g u : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (ib : Integrable u μ) (ub : ∀ x, |f x - g x| ≤ u x) :
    1-‖phi μ f‖^2 ≤ 1-‖phi μ g‖^2 + 4*∫ x,u x ∂μ := by
  have w : ‖phi μ f - phi μ g‖ ≤ 2*∫ x,u x ∂μ := by
    change ‖(∫ x,wave (f x) ∂μ) - (∫ x,wave (g x) ∂μ)‖ ≤ _
    rw [←integral_sub (wave_int μ mf) (wave_int μ mg),←integral_const_mul]
    exact norm_integral_le_of_norm_le (ib.const_mul 2)
      (ae_of_all μ fun x => (wave_diff _ _).trans (by linarith only [ub x]))
  have v := ((abs_norm_sub_norm_le _ _).trans w)
  have b := add_le_add (char_le μ f) (char_le μ g)
  have a := abs_nonneg (‖phi μ f‖-‖phi μ g‖)
  linarith only [mul_le_mul_of_nonneg_right (neg_le_abs (‖phi μ f‖-‖phi μ g‖))
    (add_nonneg (norm_nonneg (phi μ f)) (norm_nonneg (phi μ g))),
    mul_le_mul_of_nonneg_right b a,v]
end Osc
end HD44.Six
