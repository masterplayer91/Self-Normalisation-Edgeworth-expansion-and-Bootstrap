/-
  §8.11, the integrated transform bound required by `relative_orthant_of_transforms`.
  For two signed smoothed densities `f = smDens P₁ ρ₁ X₁ v`, `g = smDens P₂ ρ₂ X₂ v`:
  * `smDens_exp_integrable`: `y ↦ e^{Σ zⱼyⱼ} smDens(y)` is integrable;
  * `fourier_smDens_diff`: `𝓕(e^{⟨a,·⟩}(f - g))(ξ) = (T₁(z) - T₂(z)) Πⱼ e^{v zⱼ²/2}`,
    `z = a - 2πiξ`, `Tₖ(z) = ∫ ρₖ e^{Σ zⱼ Xₖⱼ}`;
  * `norm_smoothing_factor`: `‖Πⱼ e^{v zⱼ²/2}‖ = exp(v(Σ aⱼ² - 4π² Σ ξⱼ²)/2)`;
  * `transform_integral_bound`: if `‖T₁(z) - T₂(z)‖ ≤ exp(aᵀCa/2) δ(ξ)` for all `ξ`, then
    `∫ ‖𝓕(e^{⟨a,·⟩}(f-g))‖ ≤ exp((aᵀCa + v|a|²)/2) ∫ δ(ξ) e^{-2π² v |ξ|²} dξ`,
    i.e. the `transform` hypothesis with `R = C + vI`.
-/
import SelfNormalized.Section811QuadForm

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {k : ℕ}

theorem smDens_exp_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ)
    (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) (z : Fin k → ℂ)
    (hint : Integrable (fun x => |ρ x| * ∏ j, Real.exp ((z j).re * X x j)) P) :
    Integrable (fun y => Complex.exp (∑ j, z j * y j) * (smDens P ρ X v y : ℂ)) := by
  set G : Ω → (Fin k → ℝ) → ℂ := fun x y =>
    (ρ x : ℂ) * ∏ j, ((gaussianPDFReal (X x j) v (y j) : ℂ) * Complex.exp (z j * y j))
  have hGm : Measurable (Function.uncurry G) := by
    simp only [G, Function.uncurry, gaussianPDFReal]
    have hXj : ∀ j, Measurable fun p : Ω × (Fin k → ℝ) => X p.1 j :=
      fun j => (measurable_pi_apply j).comp (hX.comp measurable_fst)
    have hρ' : Measurable fun p : Ω × (Fin k → ℝ) => ρ p.1 := hρ.comp measurable_fst
    refine (Complex.measurable_ofReal.comp hρ').mul (Finset.measurable_prod _ fun j _ => ?_)
    have hy : Measurable fun p : Ω × (Fin k → ℝ) => p.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact (Complex.measurable_ofReal.comp
      ((((hy.sub (hXj j)).pow_const 2).neg.div_const _).exp.const_mul _)).mul
      ((measurable_const.mul (Complex.measurable_ofReal.comp hy)).cexp)
  have normG : ∀ x y, ‖G x y‖ = |ρ x| * ∏ j, (gaussianPDFReal (X x j) v (y j) *
      Real.exp ((z j).re * y j)) := fun x y => by
    simp only [G]
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), Complex.norm_exp]
    simp
  have hGint : Integrable (Function.uncurry G) (P.prod volume) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun x => ?_
      show Integrable (fun y => G x y) volume
      exact (Integrable.fintype_prod (f := fun j t => (gaussianPDFReal (X x j) v t : ℂ) *
        Complex.exp (z j * t)) fun j => pdf_cexp_integrable _ hv _).const_mul _
    · show Integrable (fun x => ∫ y, ‖G x y‖) P
      simp_rw [normG]
      have e : ∀ x, ∫ y : Fin k → ℝ, |ρ x| * ∏ j, (gaussianPDFReal (X x j) v (y j) *
          Real.exp ((z j).re * y j)) = (∏ j, Real.exp (v * (z j).re ^ 2 / 2)) *
            (|ρ x| * ∏ j, Real.exp ((z j).re * X x j)) := fun x => by
        rw [integral_const_mul, prod_pdf_exp_integral _ hv, mul_left_comm,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]; ring_nf
      simp_rw [e]
      exact hint.const_mul _
  have hL : ∀ y, Complex.exp (∑ j, z j * y j) * (smDens P ρ X v y : ℂ) = ∫ x, G x y ∂P :=
    fun y => by
    unfold smDens
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext x
    simp only [G]
    push_cast
    rw [Finset.prod_mul_distrib, Complex.exp_sum]
    ring
  simp_rw [hL]
  exact hGint.integral_prod_right

theorem fourier_smDens_diff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [SFinite P₁] (P₂ : Measure Ω₂) [SFinite P₂]
    (ρ₁ : Ω₁ → ℝ) (hρ₁ : Measurable ρ₁) (X₁ : Ω₁ → Fin k → ℝ) (hX₁ : Measurable X₁)
    (ρ₂ : Ω₂ → ℝ) (hρ₂ : Measurable ρ₂) (X₂ : Ω₂ → Fin k → ℝ) (hX₂ : Measurable X₂)
    {v : ℝ≥0} (hv : v ≠ 0) (a : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin k))
    (h₁ : Integrable (fun x => |ρ₁ x| * ∏ j, Real.exp (a j * X₁ x j)) P₁)
    (h₂ : Integrable (fun x => |ρ₂ x| * ∏ j, Real.exp (a j * X₂ x j)) P₂) :
    𝓕 (tilted ((WithLp.equiv 2 (Fin k → ℝ)).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) =>
          smDens P₁ ρ₁ X₁ v (WithLp.equiv 2 _ y) - smDens P₂ ρ₂ X₂ v (WithLp.equiv 2 _ y))) ξ =
      ((∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
        ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂) *
        ∏ j, Complex.exp (v * ((a j : ℂ) - 2 * π * ξ j * I) ^ 2 / 2) := by
  set z : Fin k → ℂ := fun j => (a j : ℂ) - 2 * π * ξ j * I
  have hre : ∀ j, (z j).re = a j := fun j => by simp [z]
  have h₁' : Integrable (fun x => |ρ₁ x| * ∏ j, Real.exp ((z j).re * X₁ x j)) P₁ := by
    simp_rw [hre]; exact h₁
  have h₂' : Integrable (fun x => |ρ₂ x| * ∏ j, Real.exp ((z j).re * X₂ x j)) P₂ := by
    simp_rw [hre]; exact h₂
  rw [fourier_tilted_vec (fun y => smDens P₁ ρ₁ X₁ v y - smDens P₂ ρ₂ X₂ v y) a ξ]
  have e : ∀ y : Fin k → ℝ, Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * y j) *
      ((smDens P₁ ρ₁ X₁ v y - smDens P₂ ρ₂ X₂ v y : ℝ) : ℂ) =
      Complex.exp (∑ j, z j * y j) * (smDens P₁ ρ₁ X₁ v y : ℂ) -
        Complex.exp (∑ j, z j * y j) * (smDens P₂ ρ₂ X₂ v y : ℂ) := fun y => by
    push_cast; ring
  simp_rw [e]
  rw [integral_sub (smDens_exp_integrable P₁ ρ₁ hρ₁ X₁ hX₁ hv z h₁')
    (smDens_exp_integrable P₂ ρ₂ hρ₂ X₂ hX₂ hv z h₂'),
    smDens_transform P₁ ρ₁ hρ₁ X₁ hX₁ hv z h₁', smDens_transform P₂ ρ₂ hρ₂ X₂ hX₂ hv z h₂',
    sub_mul]

end

theorem norm_smoothing_factor {k : ℕ} (v : ℝ≥0) (a : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :
    ‖∏ j, Complex.exp (v * ((a j : ℂ) - 2 * π * ξ j * I) ^ 2 / 2)‖ =
      Real.exp (v * (∑ j, a j ^ 2) / 2) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) := by
  rw [norm_prod]
  simp_rw [Complex.norm_exp]
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sq, Complex.mul_re, Complex.mul_im]
  ring

/-- **The integrated transform bound.** -/
theorem transform_integral_bound {k : ℕ} (v : ℝ≥0) (a : Fin k → ℝ) (Q : ℝ)
    (F : EuclideanSpace ℝ (Fin k) → ℂ) (T : EuclideanSpace ℝ (Fin k) → ℂ)
    (hF : ∀ ξ, F ξ = T ξ * ∏ j, Complex.exp (v * ((a j : ℂ) - 2 * π * ξ j * I) ^ 2 / 2))
    (δ : EuclideanSpace ℝ (Fin k) → ℝ)
    (hT : ∀ ξ, ‖T ξ‖ ≤ Real.exp (Q / 2) * δ ξ)
    (hδ : Integrable (fun ξ => δ ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)))) :
    ∫ ξ, ‖F ξ‖ ≤ Real.exp ((Q + v * ∑ j, a j ^ 2) / 2) *
      ∫ ξ, δ ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _) (hδ.const_mul _)
    (ae_of_all _ fun ξ => ?_)
  simp only
  rw [hF, norm_mul, norm_smoothing_factor]
  have h0 : 0 ≤ Real.exp (v * (∑ j, a j ^ 2) / 2) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) :=
    by positivity
  calc ‖T ξ‖ * (Real.exp (v * (∑ j, a j ^ 2) / 2) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)))
      ≤ Real.exp (Q / 2) * δ ξ * (Real.exp (v * (∑ j, a j ^ 2) / 2) *
          Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := mul_le_mul_of_nonneg_right (hT ξ) h0
    _ = _ := by
        rw [show (Q + v * ∑ j, a j ^ 2) / 2 = Q / 2 + v * (∑ j, a j ^ 2) / 2 by ring,
          Real.exp_add]
        ring

end Section811
end OrdinaryWildThreeHalves
