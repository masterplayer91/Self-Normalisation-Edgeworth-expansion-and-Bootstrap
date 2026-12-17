/-
  §8.11, regularity of the transforms in the frequency variable.
  * `gauss_euclid_integrable`: `ξ ↦ e^{-c‖ξ‖²}` is integrable on `ℝᵏ`;
  * `norm_transform_integrand`, `transform_norm_le`: `‖T(a - 2πiξ)‖ ≤ ∫ |ρ| e^{a·X}`;
  * `transform_continuous`: `ξ ↦ T(a - 2πiξ)` is continuous (dominated convergence);
  * `transform_diff_L1`: `‖T₁ - T₂‖ e^{-2π²v‖ξ‖²}` is integrable, discharging that hypothesis of
    `smoothed_orthant_of_L1` (`smoothed_orthant_L1`).
-/
import SelfNormalized.Section811TopBand

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gauss_euclid_integrable {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin k) => Real.exp (-(c * ‖ξ‖ ^ 2))) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin k))
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  refine h.congr (ae_of_all _ fun ξ => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}

theorem norm_transform_integrand (ρ : Ω → ℝ) (X : Ω → Fin k → ℝ) (a ξ : Fin k → ℝ) (x : Ω) :
    ‖(ρ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X x j)‖ =
      |ρ x| * ∏ j, Real.exp (a j * X x j) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, ← Real.exp_sum]
  congr 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]

theorem transform_norm_le (ρ : Ω → ℝ) (X : Ω → Fin k → ℝ) (a ξ : Fin k → ℝ) :
    ‖∫ x, (ρ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X x j) ∂P‖ ≤
      ∫ x, |ρ x| * ∏ j, Real.exp (a j * X x j) ∂P := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun x => norm_transform_integrand ρ X a ξ x)

theorem transform_continuous (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ)
    (hX : Measurable X) (a : Fin k → ℝ)
    (hint : Integrable (fun x => |ρ x| * ∏ j, Real.exp (a j * X x j)) P) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin k) =>
      ∫ x, (ρ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X x j) ∂P) := by
  refine continuous_of_dominated (bound := fun x => |ρ x| * ∏ j, Real.exp (a j * X x j))
    (fun ξ => ?_) (fun ξ => ae_of_all _ fun x => le_of_eq (norm_transform_integrand ρ X a ξ x))
    hint (ae_of_all _ fun x => ?_)
  · have hXj : ∀ j, Measurable fun x => X x j := fun j => (measurable_pi_apply j).comp hX
    refine (Measurable.aestronglyMeasurable ?_)
    refine (Complex.measurable_ofReal.comp hρ).mul (Complex.measurable_exp.comp ?_)
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Complex.measurable_ofReal.comp (hXj j))
  · have hc : ∀ j, Continuous fun ξ : EuclideanSpace ℝ (Fin k) => ξ j := fun j =>
      (continuous_apply j).comp (PiLp.continuous_equiv 2 _)
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    refine continuous_finset_sum _ fun j _ => ?_
    refine Continuous.mul ?_ continuous_const
    exact continuous_const.sub (((continuous_const.mul
      (Complex.continuous_ofReal.comp (hc j)))).mul continuous_const)

end

/-- The `L¹` integrability of the smoothed transform difference. -/
theorem transform_diff_L1 {k : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (ρ₁ : Ω₁ → ℝ) (hρ₁ : Measurable ρ₁) (X₁ : Ω₁ → Fin k → ℝ) (hX₁ : Measurable X₁)
    (ρ₂ : Ω₂ → ℝ) (hρ₂ : Measurable ρ₂) (X₂ : Ω₂ → Fin k → ℝ) (hX₂ : Measurable X₂)
    {v : ℝ≥0} (hv : v ≠ 0) (a : Fin k → ℝ)
    (h₁ : Integrable (fun x => |ρ₁ x| * ∏ j, Real.exp (a j * X₁ x j)) P₁)
    (h₂ : Integrable (fun x => |ρ₂ x| * ∏ j, Real.exp (a j * X₂ x j)) P₂) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
        ‖(∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
          ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  set M := (∫ x, |ρ₁ x| * ∏ j, Real.exp (a j * X₁ x j) ∂P₁) +
    ∫ x, |ρ₂ x| * ∏ j, Real.exp (a j * X₂ x j) ∂P₂
  have hcont := ((transform_continuous P₁ ρ₁ hρ₁ X₁ hX₁ a h₁).sub
    (transform_continuous P₂ ρ₂ hρ₂ X₂ hX₂ a h₂)).norm
  refine ((gauss_euclid_integrable hv').const_mul M).mono'
    ((hcont.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.pow 2)).neg)).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (norm_sub_le _ _).trans (add_le_add (transform_norm_le P₁ ρ₁ X₁ a _)
    (transform_norm_le P₂ ρ₂ X₂ a _))

end Section811
end OrdinaryWildThreeHalves
