import HD44.Window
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
open GaussianPair (N density dens0_pos)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f w : Ω → ℝ} {S : Set Ω}
def integrand (F : ℝ → ℂ) (t z : ℝ) := gaussianPDFReal 0 1 (t*z)*‖F z‖

theorem scaled (F : ℝ → ℂ) (tp : 0 < t) :
    (∫ z,‖F (z/t)‖ ∂N) = t * ∫ z,integrand F t z := by
  rw [N,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have e := Measure.integral_comp_inv_mul_left (integrand F t) t
  rw [abs_of_pos tp,smul_eq_mul] at e
  rw [←e]
  apply integral_congr_ae
  filter_upwards with z
  rw [integrand,mul_inv_cancel_left₀ tp.ne',←div_eq_inv_mul,smul_eq_mul]

theorem scale_down (F : ℝ → ℂ) (rp : 0 < r) (rt : r ≤ t) (int : Integrable (integrand F r)) :
    (∫ z, ‖F (z/t)‖ ∂N) ≤ t*(∫ z,integrand F r z) := by
  have tp := rp.trans_le rt
  rw [scaled F tp]
  apply mul_le_mul_of_nonneg_left _ tp.le
  by_cases q : Integrable (integrand F t)
  · apply integral_mono q int
    intro z
    unfold integrand
    rw [density,density]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ dens0_pos.le
    apply exp_le_exp.mpr
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le rt 2) (sq_nonneg z)]
  rw [integral_undef q]
  exact integral_nonneg fun z => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (norm_nonneg _)

theorem by_scale (mf : Measurable f) (bw : BD w) (wn : ∀ x,0 ≤ w x)
    (ms : MeasurableSet S) (rp : 0 < r) (rt : r ≤ t)
    (sub : ∀ x ∈ S, |f x| ≤ t ∧ 1 ≤ w x)
    (int : Integrable (integrand (FT μ f w) r))
    (price : (∫ z,integrand (FT μ f w) r z) ≤ b) :
    μ.real S ≤ 2*t*b :=
  (window mf bw wn ms (rp.trans_le rt) sub).trans
    ((mul_le_mul_of_nonneg_left ((scale_down _ rp rt int).trans
      (mul_le_mul_of_nonneg_left price (rp.trans_le rt).le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

end Window
end HD44.Six
