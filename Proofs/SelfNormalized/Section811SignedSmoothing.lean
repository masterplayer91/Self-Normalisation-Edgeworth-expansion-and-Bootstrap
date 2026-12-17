/-
  §8.11, signed Gaussian smoothing.
  For a finite measure `π` on `Ω`, a real weight `ρ` and `X : Ω → ℝ^k`, put
    `smDens y = ∫ ρ(x) Πⱼ φ_{X_j(x), v}(yⱼ) dP(x)`  (`v = σ²`).
  * `pdf_exp_integrable`, `pdf_cexp_integral`: one-dimensional Gaussian complex mgf in density form;
  * `smDens_transform`: `∫ e^{Σ zⱼ yⱼ} smDens(y) dy = (∫ ρ e^{Σ zⱼ Xⱼ} dπ) Πⱼ e^{v zⱼ²/2}`
    for every complex `z`, under the exponential moment condition
    `∫ |ρ| Πⱼ e^{Re zⱼ Xⱼ} dπ < ∞`.
  With `ρ = 1`, `π` = law of the multipliers this is the smoothed lifted vector; with
  `ρ = 1 + Σ qᵢ`, `π` = Gaussian pairs, the smoothed Edgeworth comparison measure.
-/
import SelfNormalized.Section811Smoothing

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem pdf_exp_integrable (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    Integrable (fun t => gaussianPDFReal m v t * Real.exp (a * t)) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (by exact_mod_cast h.symm))
  have h := ((integrable_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)).comp_sub_right
    (m + v * a)).const_mul ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (a * m + v * a ^ 2 / 2))
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem pdf_exp_integral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    ∫ t, (gaussianPDFReal m v t : ℂ) * Complex.exp (z * t) = Complex.exp (z * m + v * z ^ 2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := m) (v := v) z
  simp only [complexMGF, id] at h
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [Complex.real_smul]

theorem pdf_cexp_integrable (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    Integrable (fun t : ℝ => (gaussianPDFReal m v t : ℂ) * Complex.exp (z * t)) := by
  have hm : Measurable fun t : ℝ => (gaussianPDFReal m v t : ℂ) * Complex.exp (z * t) :=
    (Complex.measurable_ofReal.comp (measurable_gaussianPDFReal m v)).mul
      (measurable_const.mul Complex.measurable_ofReal).cexp
  refine (pdf_exp_integrable m hv z.re).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
    Complex.norm_exp]
  simp

theorem pdf_exp_integral_real (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ t, gaussianPDFReal m v t * Real.exp (a * t) = Real.exp (a * m + v * a ^ 2 / 2) := by
  have h := pdf_exp_integral m hv (a : ℂ)
  have : ∫ t, (gaussianPDFReal m v t : ℂ) * Complex.exp ((a : ℂ) * t) =
      ((∫ t, gaussianPDFReal m v t * Real.exp (a * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext t; push_cast; rfl
  rw [this] at h
  exact_mod_cast h

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {k : ℕ}

/-- The signed smoothed density. -/
def smDens (ρ : Ω → ℝ) (X : Ω → Fin k → ℝ) (v : ℝ≥0) (y : Fin k → ℝ) : ℝ :=
  ∫ x, ρ x * ∏ j, gaussianPDFReal (X x j) v (y j) ∂P

theorem prod_pdf_cexp_integral (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (z : Fin k → ℂ) :
    ∫ y : Fin k → ℝ, ∏ j, (gaussianPDFReal (m j) v (y j) : ℂ) * Complex.exp (z j * y j) =
      ∏ j, Complex.exp (z j * m j + v * z j ^ 2 / 2) := by
  rw [integral_fintype_prod_eq_prod (f := fun j t => (gaussianPDFReal (m j) v t : ℂ) *
    Complex.exp (z j * t))]
  exact Finset.prod_congr rfl fun j _ => pdf_exp_integral (m j) hv (z j)

theorem prod_pdf_exp_integral (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : Fin k → ℝ) :
    ∫ y : Fin k → ℝ, ∏ j, gaussianPDFReal (m j) v (y j) * Real.exp (a j * y j) =
      ∏ j, Real.exp (a j * m j + v * a j ^ 2 / 2) := by
  rw [integral_fintype_prod_eq_prod (f := fun j t => gaussianPDFReal (m j) v t *
    Real.exp (a j * t))]
  exact Finset.prod_congr rfl fun j _ => pdf_exp_integral_real (m j) hv (a j)

/-- **Transform of the signed smoothed density.** -/
theorem smDens_transform (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ) (hX : Measurable X)
    {v : ℝ≥0} (hv : v ≠ 0) (z : Fin k → ℂ)
    (hint : Integrable (fun x => |ρ x| * ∏ j, Real.exp ((z j).re * X x j)) P) :
    ∫ y, Complex.exp (∑ j, z j * y j) * (smDens P ρ X v y : ℂ) =
      (∫ x, (ρ x : ℂ) * Complex.exp (∑ j, z j * X x j) ∂P) *
        ∏ j, Complex.exp (v * z j ^ 2 / 2) := by
  set G : Ω → (Fin k → ℝ) → ℂ := fun x y =>
    (ρ x : ℂ) * ∏ j, ((gaussianPDFReal (X x j) v (y j) : ℂ) * Complex.exp (z j * y j))
  have hGm : Measurable (Function.uncurry G) := by
    simp only [G, Function.uncurry, gaussianPDFReal]
    have := hX
    have hXj : ∀ j, Measurable fun p : Ω × (Fin k → ℝ) => X p.1 j :=
      fun j => (measurable_pi_apply j).comp (hX.comp measurable_fst)
    have hρ' : Measurable fun p : Ω × (Fin k → ℝ) => ρ p.1 := hρ.comp measurable_fst
    refine (Complex.measurable_ofReal.comp hρ').mul (Finset.measurable_prod _ fun j _ => ?_)
    have hy : Measurable fun p : Ω × (Fin k → ℝ) => p.2 j := (measurable_pi_apply j).comp measurable_snd
    exact (Complex.measurable_ofReal.comp ((((hy.sub (hXj j)).pow_const 2).neg.div_const _).exp.const_mul _)).mul
      ((measurable_const.mul (Complex.measurable_ofReal.comp hy)).cexp)
  have normG : ∀ x y, ‖G x y‖ = |ρ x| * ∏ j, (gaussianPDFReal (X x j) v (y j) *
      Real.exp ((z j).re * y j)) := fun x y => by
    simp only [G]
    rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      Complex.norm_exp]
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
  -- rewrite the left side
  have hL : ∀ y, Complex.exp (∑ j, z j * y j) * (smDens P ρ X v y : ℂ) = ∫ x, G x y ∂P := fun y => by
    unfold smDens
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext x
    simp only [G]
    push_cast
    rw [Finset.prod_mul_distrib, Complex.exp_sum]
    ring
  simp_rw [hL]
  rw [← integral_integral_swap hGint]
  have hR : ∀ x, ∫ y, G x y = (ρ x : ℂ) * Complex.exp (∑ j, z j * X x j) *
      ∏ j, Complex.exp (v * z j ^ 2 / 2) := fun x => by
    simp only [G]
    rw [integral_const_mul, prod_pdf_cexp_integral _ hv, mul_assoc, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_add]
  simp_rw [hR]
  rw [integral_mul_const]

end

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

section Props
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {k : ℕ}

theorem pdf_le (m : ℝ) (v : ℝ≥0) (t : ℝ) : gaussianPDFReal m v t ≤ (Real.sqrt (2 * π * v))⁻¹ := by
  unfold gaussianPDFReal
  have h1 : Real.exp (-(t - m) ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (t - m)]) (by positivity)
  have h2 : 0 ≤ (Real.sqrt (2 * π * v))⁻¹ := by positivity
  nlinarith

theorem prod_pdf_integral (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : Fin k → ℝ, ∏ j, gaussianPDFReal (m j) v (y j) = 1 := by
  rw [integral_fintype_prod_eq_prod (f := fun j t => gaussianPDFReal (m j) v t)]
  exact Finset.prod_eq_one fun j _ => integral_gaussianPDFReal_eq_one _ hv

theorem smDens_kernel_measurable (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ)
    (hX : Measurable X) (v : ℝ≥0) :
    Measurable fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j) := by
  refine (hρ.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => ?_)
  have hy : Measurable fun p : Ω × (Fin k → ℝ) => p.2 j := (measurable_pi_apply j).comp measurable_snd
  have hXj : Measurable fun p : Ω × (Fin k → ℝ) => X p.1 j :=
    (measurable_pi_apply j).comp (hX.comp measurable_fst)
  simp only [gaussianPDFReal]
  exact ((((hy.sub hXj).pow_const 2).neg.div_const _).exp.const_mul _)

theorem smDens_kernel_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j))
      (P.prod volume) := by
  rw [integrable_prod_iff (smDens_kernel_measurable ρ hρ X hX v).aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun x => ?_
    show Integrable (fun y : Fin k → ℝ => ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)) volume
    exact (Integrable.fintype_prod (f := fun j t => gaussianPDFReal (X x j) v t)
      fun j => integrable_gaussianPDFReal _ _).const_mul _
  · show Integrable (fun x => ∫ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖) P
    have e : ∀ x, ∫ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖ = |ρ x| := fun x => by
      have : ∀ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖ =
          |ρ x| * ∏ j, gaussianPDFReal (X x j) v (y j) := fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
          gaussianPDFReal_nonneg _ _ _)]
      simp_rw [this]
      rw [integral_const_mul, prod_pdf_integral _ hv, mul_one]
    simp_rw [e]
    exact hρi.abs

theorem smDens_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (smDens P ρ X v) := by
  exact (smDens_kernel_integrable P ρ hρ hρi X hX hv).integral_prod_right

theorem smDens_continuous (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) (v : ℝ≥0) :
    Continuous (smDens P ρ X v) := by
  unfold smDens
  refine continuous_of_dominated (bound := fun x => |ρ x| * (Real.sqrt (2 * π * v))⁻¹ ^ k)
    (fun y => ?_) (fun y => ae_of_all _ fun x => ?_) (hρi.abs.mul_const _)
    (ae_of_all _ fun x => ?_)
  · exact ((smDens_kernel_measurable ρ hρ X hX v).comp (measurable_id.prodMk measurable_const))
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
      gaussianPDFReal_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ∏ j, gaussianPDFReal (X x j) v (y j) ≤ ∏ _j : Fin k, (Real.sqrt (2 * π * v))⁻¹ :=
          Finset.prod_le_prod (fun j _ => gaussianPDFReal_nonneg _ _ _) fun j _ => pdf_le _ _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine continuous_const.mul (continuous_finset_prod _ fun j _ => ?_)
    simp only [gaussianPDFReal]
    fun_prop

theorem pi_gaussian_real (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun j => gaussianReal (m j) v).real S =
      ∫ y in S, ∏ j, gaussianPDFReal (m j) v (y j) := by
  have hint : Integrable (fun y : Fin k → ℝ => ∏ j, gaussianPDFReal (m j) v (y j)) :=
    Integrable.fintype_prod (f := fun j t => gaussianPDFReal (m j) v t)
      fun j => integrable_gaussianPDFReal _ _
  rw [pi_gaussian_density m hv, measureReal_def, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun y => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun y _ =>
      Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)]

/-- **Set integrals of the signed smoothed density.** -/
theorem smDens_setIntegral (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    ∫ y in S, smDens P ρ X v y =
      ∫ x, ρ x * (Measure.pi fun j => gaussianReal (X x j) v).real S ∂P := by
  have hK := smDens_kernel_integrable P ρ hρ hρi X hX hv
  set F : Ω → (Fin k → ℝ) → ℝ := fun x y => S.indicator (fun y =>
    ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)) y
  have hF : Integrable (Function.uncurry F) (P.prod volume) := by
    refine hK.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hm := smDens_kernel_measurable ρ hρ X hX v
      have : Function.uncurry F = (S.indicator fun _ => (1:ℝ)) ∘ Prod.snd *
          fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j) := by
        funext p; simp only [Function.uncurry, F, Pi.mul_apply, Function.comp_apply]
        by_cases h : p.2 ∈ S <;> simp [Set.indicator, h]
      rw [this]
      exact (((measurable_const.indicator hS).comp measurable_snd).mul hm).aestronglyMeasurable
    · simp only [Function.uncurry, F]
      by_cases h : p.2 ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_not_mem h, norm_zero]; exact norm_nonneg _
  rw [← integral_indicator hS]
  have hL : S.indicator (smDens P ρ X v) = fun y => ∫ x, F x y ∂P := by
    funext y; unfold smDens
    by_cases h : y ∈ S
    · simp only [F, Set.indicator_of_mem h]
    · simp only [F, Set.indicator_of_not_mem h, integral_zero]
  rw [hL, ← integral_integral_swap hF]
  congr 1; funext x
  simp only [F]
  rw [integral_indicator hS, integral_const_mul, pi_gaussian_real _ hv hS]

end Props

end Section811
end OrdinaryWildThreeHalves
