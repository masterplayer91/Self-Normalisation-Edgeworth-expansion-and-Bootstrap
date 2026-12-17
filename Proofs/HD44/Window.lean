import HD44.TwoSlices
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Window
open Mill
open GaussianPair (N bit bit_mean bd_bit)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f w : Ω → ℝ} {S : Set Ω}
def wave (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def FT (μ : Measure Ω) (f w : Ω → ℝ) (t : ℝ) :=
  ∫ z, (w z:ℂ)*wave (t*f z) ∂μ
theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_normal (v : ℝ) :
    (∫ z, wave (v*z) ∂N) = (Real.exp (-v^2/2) : ℝ) := by
  rw [show (∫ z,wave (v*z) ∂N) = _ from std_cf v,Complex.ofReal_exp]
  push_cast; try rfl

theorem avg (μ : Measure Ω) [IsProbabilityMeasure μ] (mf : Measurable f)
    (bw : BD w) (t : ℝ) :
    (∫ x,w x*exp (-(f x/t)^2/2) ∂μ) ≤ ∫ z,‖FT μ f w (z/t)‖ ∂N := by
  let F (x : Ω) (z : ℝ) := (w x:ℂ)*wave ((f x/t)*z)
  obtain ⟨B,_,h⟩ := bw.cap
  have mw := bw.m
  have i : Integrable (Function.uncurry F) (μ.prod N) := by
    apply complex_bdd (C:=B)
    · unfold Function.uncurry F wave;fun_prop
    · rintro ⟨x,z⟩
      simp only [Function.uncurry_apply_pair,F,norm_mul,wave_norm,mul_one,
        Complex.norm_real,Real.norm_eq_abs]
      exact h _
  have e : Complex.ofReal (∫ x,w x*exp (-(f x/t)^2/2) ∂μ) =
      ∫ z, FT μ f w (z/t) ∂N := by
    rw [←integral_complex_ofReal]
    simp only [Complex.ofReal_mul,←wave_normal,←integral_const_mul]
    rw [integral_integral_swap i]
    have q (x : Ω) (z : ℝ) : F x z = (w x:ℂ)*wave (z/t*f x) := by
      unfold F;rw [show f x/t*z=z/t*f x by ring]
    simp only [q,FT]
  have u := norm_integral_le_integral_norm (μ:=N) (fun z => FT μ f w (z/t))
  rw [←e,Complex.norm_real,Real.norm_eq_abs] at u
  exact (le_abs_self _).trans u

theorem window (mf : Measurable f) (bw : BD w) (wn : ∀ x,0 ≤ w x)
    (ms : MeasurableSet S) (tp : 0 < t)
    (sub : ∀ x ∈ S, |f x| ≤ t ∧ 1 ≤ w x) :
    μ.real S ≤ 2 * ∫ z, ‖FT μ f w (z/t)‖ ∂N := by
  have u : Integrable (fun x => w x * exp (-(f x/t)^2/2)) μ := by
    have mw := bw.m
    apply (bw.int μ).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    rw [abs_of_nonneg (wn x)]
    exact mul_le_of_le_one_right (wn x) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (f x/t)]))
  have h (x) : bit S x ≤ 2*(w x*exp (-(f x/t)^2/2)) := by
    by_cases hx : x ∈ S
    · obtain ⟨a,b⟩ := sub x hx
      have y : |f x/t| ≤ 1 := by rw [abs_div,abs_of_pos tp,div_le_one tp]; exact a
      have d := pow_le_pow_left₀ (abs_nonneg _) y 2
      rw [sq_abs] at d
      have q := add_one_le_exp (-(f x/t)^2/2)
      simp only [bit,Set.indicator_of_mem hx]
      nlinarith only [q,d,mul_le_mul_of_nonneg_right b (exp_nonneg (-(f x/t)^2/2))]
    rw [bit,Set.indicator_of_not_mem hx]
    exact mul_nonneg (by norm_num) (mul_nonneg (wn x) (exp_nonneg _))
  have q := integral_mono ((bd_bit ms).int μ) (u.const_mul 2) h
  rw [bit_mean μ ms,integral_const_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_left (avg μ mf bw t) (by norm_num))

end Window
end HD44.Six
