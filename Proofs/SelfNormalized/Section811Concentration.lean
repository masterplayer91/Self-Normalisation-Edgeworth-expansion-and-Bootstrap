/-
  §8.11, anti-concentration from the transform (Gaussian-kernel smoothing inequality).
  For a real random variable `X`, `κ > 0` and `K_κ = ∫ exp(-κ²ξ²/2) dξ`,
    `P(|X - t| ≤ κ) ≤ (e^{1/2}/K_κ) ‖∫ φ_X(ξ) e^{-iξt} e^{-κ²ξ²/2} dξ‖`,  `φ_X(ξ) = E e^{iξX}`,
  and hence `≤ (e^{1/2}/K_κ) ∫ g(ξ) e^{-κ²ξ²/2} dξ` whenever `‖φ_X‖ ≤ g` with `g` integrable
  against the Gaussian weight. Combined with the transform damping of the lifted statistic, this
  bounds the second term of `strip_split`.
-/
import SelfNormalized.Section811Strip

open MeasureTheory Real Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The Gaussian kernel: `∫ e^{-κ²ξ²/2 + iyξ} dξ = K_κ e^{-y²/(2κ²)}`. -/
theorem gauss_kernel {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    ∫ ξ : ℝ, Complex.exp (-(κ ^ 2 / 2 : ℝ) * (ξ : ℂ) ^ 2 + (y * I) * ξ) =
      ((∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(y ^ 2 / (2 * κ ^ 2) : ℝ)) := by
  have hb : (-(κ ^ 2 / 2 : ℝ) : ℂ).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; have : 0 < κ ^ 2 / 2 := by positivity
    linarith
  have h1 := integral_cexp_quadratic hb (y * I) 0
  have h0 := integral_cexp_quadratic hb 0 0
  simp only [add_zero, zero_mul, zero_sub, zero_pow two_ne_zero, zero_div, neg_zero,
    Complex.exp_zero, mul_one] at h0
  have hK : ∫ ξ : ℝ, Complex.exp (-(κ ^ 2 / 2 : ℝ) * (ξ : ℂ) ^ 2) =
      ((∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; ext ξ; push_cast; ring_nf
  simp only [add_zero] at h1
  rw [h1, ← hK, h0]
  congr 1
  have hκ2 : (κ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hκ 2).ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

theorem gauss_norm_const_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := by
  rw [integral_gaussian]; positivity

/-- **Gaussian-kernel concentration inequality.** -/
theorem gauss_concentration {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    μ.real {ω | |X ω - t| ≤ κ} ≤
      Real.exp (1 / 2) / (∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) *
        ‖∫ ξ : ℝ, (∫ ω, Complex.exp (ξ * X ω * I) ∂μ) * Complex.exp (-(ξ * t * I)) *
          Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)‖ := by
  set K := ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
  have hK := gauss_norm_const_pos hκ
  set f : Ω → ℝ := fun ω => Real.exp (-((X ω - t) ^ 2 / (2 * κ ^ 2)))
  have fm : Measurable f := by fun_prop
  have fint : Integrable f μ := (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ (X ω - t) ^ 2 / (2 * κ ^ 2) := by positivity
      linarith)
  -- Markov
  have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) fint
    (Real.exp (-(1 / 2)))
  have sub : {ω | |X ω - t| ≤ κ} ⊆ {ω | Real.exp (-(1 / 2)) ≤ f ω} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    apply Real.exp_le_exp.mpr
    have h1 : (X ω - t) ^ 2 ≤ κ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have : (X ω - t) ^ 2 / (2 * κ ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have step1 : μ.real {ω | |X ω - t| ≤ κ} ≤ Real.exp (1 / 2) * ∫ ω, f ω ∂μ := by
    have hm := measureReal_mono (μ := μ) sub (measure_ne_top _ _)
    have e : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    calc μ.real {ω | |X ω - t| ≤ κ} = Real.exp (1 / 2) * (Real.exp (-(1 / 2)) *
          μ.real {ω | |X ω - t| ≤ κ}) := by rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp (1 / 2) * (Real.exp (-(1 / 2)) * μ.real {ω | Real.exp (-(1 / 2)) ≤ f ω}) := by
          gcongr
      _ ≤ _ := by gcongr
  -- Fourier representation of the kernel
  set F : Ω → ℝ → ℂ := fun ω ξ => Complex.exp (-(κ ^ 2 / 2 : ℝ) * (ξ : ℂ) ^ 2 + ((X ω - t) * I) * ξ)
  have hF : ∀ ω, ∫ ξ, F ω ξ = (K : ℂ) * (f ω : ℂ) := fun ω => by
    simp only [F, f]
    have := gauss_kernel hκ (X ω - t)
    push_cast at this ⊢
    rw [this]
  have Fint : Integrable (Function.uncurry F) (μ.prod volume) := by
    have g : Integrable (fun z : Ω × ℝ => (1:ℝ) * Real.exp (-(κ ^ 2 / 2) * z.2 ^ 2))
        (μ.prod volume) :=
      (integrable_const (1:ℝ)).mul_prod (integrable_exp_neg_mul_sq (by positivity))
    refine g.mono' ?_ (ae_of_all _ fun z => ?_)
    · simp only [Function.uncurry, F]
      have : Measurable fun z : Ω × ℝ => Complex.exp (-(κ ^ 2 / 2 : ℝ) * (z.2 : ℂ) ^ 2 +
          ((X z.1 - t) * I) * z.2) := by fun_prop
      exact this.aestronglyMeasurable
    · simp only [Function.uncurry, F, one_mul, Complex.norm_exp]
      apply le_of_eq; congr 1
      simp [Complex.add_re, Complex.mul_re, sq]
  have swap := integral_integral_swap Fint
  -- assemble
  have hfC : ((∫ ω, f ω ∂μ : ℝ) : ℂ) = (K : ℂ)⁻¹ *
      ∫ ξ : ℝ, (∫ ω, Complex.exp (ξ * X ω * I) ∂μ) * Complex.exp (-(ξ * t * I)) *
        Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := by
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hf' : ((∫ ω, f ω ∂μ : ℝ) : ℂ) = ∫ ω, (f ω : ℂ) ∂μ := integral_complex_ofReal.symm
    rw [eq_inv_mul_iff_mul_eq₀ hKc, hf', ← integral_const_mul]
    have l : ∀ ω, (K : ℂ) * (f ω : ℂ) = ∫ ξ, F ω ξ := fun ω => (hF ω).symm
    simp_rw [l]
    rw [swap]
    congr 1; ext ξ
    rw [← integral_mul_const, ← integral_mul_const]
    congr 1; ext ω
    simp only [F]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have step2 : ∫ ω, f ω ∂μ ≤ K⁻¹ *
      ‖∫ ξ : ℝ, (∫ ω, Complex.exp (ξ * X ω * I) ∂μ) * Complex.exp (-(ξ * t * I)) *
        Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)‖ := by
    have h0 : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg fun ω => (Real.exp_pos _).le
    have := congrArg (‖·‖) hfC
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, norm_mul, norm_inv] at this
    rw [this, abs_of_pos hK]
  calc μ.real {ω | |X ω - t| ≤ κ} ≤ Real.exp (1 / 2) * ∫ ω, f ω ∂μ := step1
    _ ≤ Real.exp (1 / 2) * (K⁻¹ * ‖∫ ξ : ℝ, (∫ ω, Complex.exp (ξ * X ω * I) ∂μ) *
        Complex.exp (-(ξ * t * I)) * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)‖) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The same with a dominating profile for the characteristic function. -/
theorem gauss_concentration_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {κ : ℝ} (hκ : 0 < κ) (t : ℝ)
    {g : ℝ → ℝ} (hg : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)))
    (hφ : ∀ ξ : ℝ, ‖∫ ω, Complex.exp (ξ * X ω * I) ∂μ‖ ≤ g ξ) :
    μ.real {ω | |X ω - t| ≤ κ} ≤
      Real.exp (1 / 2) / (∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) *
        ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := by
  refine (gauss_concentration μ hX hκ t).trans ?_
  have hK := gauss_norm_const_pos hκ
  gcongr
  refine norm_integral_le_of_norm_le hg (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : ‖Complex.exp (-(ξ * t * I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, mul_one]
  exact mul_le_mul_of_nonneg_right (hφ ξ) (Real.exp_pos _).le

end Section811
end OrdinaryWildThreeHalves
