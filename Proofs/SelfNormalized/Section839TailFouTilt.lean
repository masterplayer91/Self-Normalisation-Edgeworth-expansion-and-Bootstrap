import SelfNormalized.Section838FouKernel
set_option maxHeartbeats 2600000

open MeasureTheory Real Complex
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The tilted function `y ↦ e^{⟨a,y⟩} h(y)` as a complex function. -/
def tilted (a : V) (h : V → ℝ) (y : V) : ℂ := ((Real.exp ⟪a, y⟫ * h y : ℝ) : ℂ)

/-- **Pointwise bound by tilted Fourier inversion.** -/
theorem tilted_pointwise (h : V → ℝ) (a : V) (hc : Continuous h)
    (hi : Integrable (tilted a h)) (hF : Integrable (𝓕 (tilted a h))) (y : V) :
    |h y| ≤ Real.exp (-⟪a, y⟫) * ∫ ξ, ‖𝓕 (tilted a h) ξ‖ := by
  have cont : Continuous (tilted a h) := by
    unfold tilted; fun_prop
  have inv := cont.fourier_inversion hi hF
  have hn : ‖tilted a h y‖ ≤ ∫ ξ, ‖𝓕 (tilted a h) ξ‖ := by
    have e2 : tilted a h y = 𝓕⁻ (𝓕 (tilted a h)) y := (congrFun inv y).symm
    rw [e2, Real.fourierIntegralInv]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm (E := ℂ) _ _ _ _ _
  have e : ‖tilted a h y‖ = Real.exp ⟪a, y⟫ * |h y| := by
    unfold tilted
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [e] at hn
  have hpos := Real.exp_pos ⟪a, y⟫
  calc |h y| = Real.exp (-⟪a, y⟫) * (Real.exp ⟪a, y⟫ * |h y|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

open Finset ProbabilityTheory
open scoped NNReal ENNReal

/-- **Euclidean identification.** The Fourier transform of the tilted function on
`EuclideanSpace` is the complex Laplace transform on `Fin k → ℝ` at `a - 2πiξ`. -/
theorem fourier_tilted_vec {k : ℕ} (h : (Fin k → ℝ) → ℝ) (a : Fin k → ℝ)
    (ξ : EuclideanSpace ℝ (Fin k)) :
    𝓕 (tilted ((WithLp.equiv 2 (Fin k → ℝ)).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => h (WithLp.equiv 2 _ y))) ξ =
      ∫ y : Fin k → ℝ, Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * y j) * (h y : ℂ) := by
  rw [Real.fourierIntegral_eq']
  rw [← (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv (Fin k))).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [tilted, smul_eq_mul, EuclideanSpace.coe_measurableEquiv_symm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_pi_apply,
    WithLp.equiv_pi_apply]
  push_cast
  rw [Equiv.apply_symm_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

end Section811
end OrdinaryWildThreeHalves
