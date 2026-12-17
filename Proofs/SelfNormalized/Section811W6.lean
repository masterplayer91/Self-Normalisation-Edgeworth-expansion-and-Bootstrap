/-
  §8.11 → (W6): the Gaussian integral of the lifted rows, with an explicit error.
  For the lift row `U = sW + r(W² - 1)`:
  * `lift_cov_nonneg`: `μ₃² ≤ μ₄ - 1` (Cauchy–Schwarz for the pair `(W, W² - 1)`);
  * `gaussian_pair_mgf`, `lift_gaussian_row`: with `G, Z` iid standard normal,
    `H = μ₃ G + √(μ₄ - 1 - μ₃²) Z`, one has `E e^{sG + rH} = exp(E U² / 2)`, i.e. the quadratic
    part of the log transform is the transform of the Gaussian pair with the covariance of
    `(W, W² - 1)`;
  * `exp_perturb`: `‖e^{Q+z} - e^Q (1 + z₀)‖ ≤ ‖e^Q‖ (‖z‖² + ‖z - z₀‖)` for `‖z‖ ≤ 1`;
  * `lifted_W6`: `E e^{ΣUᵢ} = Π_i E e^{sᵢGᵢ + rᵢHᵢ} · (1 + Σ E Uᵢ³ / 6) + R` with
    `‖R‖ ≤ ‖Π_i E e^{sᵢGᵢ + rᵢHᵢ}‖ ((Σ bᵢ³/6 + Σ bᵢ⁴)² + Σ bᵢ⁴)`:
    the Gaussian integral times the cubic polynomial, with error d_J.
-/
import SelfNormalized.Section811LiftedLog

open MeasureTheory Real Finset Complex ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem weight_pow_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (k : ℕ) : Integrable (fun w : ℝ => w ^ k) (ν : Measure ℝ) := by
  refine (integrable_const (B ^ k)).mono' (measurable_id.pow_const k).aestronglyMeasurable
    ((weight_support weights).mono fun w hw => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hw k

/-- `μ₃² ≤ μ₄ - 1`: the covariance of `(W, W² - 1)` is positive semidefinite. -/
theorem lift_cov_nonneg {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) :
    (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 := by
  set m := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  have i := weight_pow_integrable weights
  have e : ∀ w : ℝ, (w ^ 2 - 1 - m * w) ^ 2 =
      w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2 + (2 * m) * w ^ 1 + 1 := fun w => by ring
  have h0 : 0 ≤ ∫ w, (w ^ 2 - 1 - m * w) ^ 2 ∂(ν : Measure ℝ) :=
    integral_nonneg fun w => sq_nonneg _
  simp_rw [e] at h0
  have a3 : Integrable (fun w : ℝ => (-2 * m) * w ^ 3) (ν : Measure ℝ) := (i 3).const_mul _
  have a2 : Integrable (fun w : ℝ => (m ^ 2 - 2) * w ^ 2) (ν : Measure ℝ) := (i 2).const_mul _
  have a1 : Integrable (fun w : ℝ => (2 * m) * w ^ 1) (ν : Measure ℝ) := (i 1).const_mul _
  have b1 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3) (ν : Measure ℝ) := (i 4).add a3
  have b2 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2)
    (ν : Measure ℝ) := b1.add a2
  have b3 : Integrable (fun w : ℝ => w ^ 4 + (-2 * m) * w ^ 3 + (m ^ 2 - 2) * w ^ 2 +
    (2 * m) * w ^ 1) (ν : Measure ℝ) := b2.add a1
  rw [integral_add b3 (integrable_const 1), integral_add b2 a1, integral_add b1 a2,
    integral_add (i 4) a3, integral_const_mul, integral_const_mul, integral_const_mul] at h0
  have w1 : ∫ w, w ^ 1 ∂(ν : Measure ℝ) = 0 := by simpa using weights.1
  rw [w1, weights.2.1] at h0
  simp at h0
  nlinarith [h0]

/-- Complex mgf of two independent standard normals. -/
theorem gaussian_pair_mgf (z₁ z₂ : ℂ) :
    ∫ p : ℝ × ℝ, Complex.exp (z₁ * p.1 + z₂ * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp (z₁ ^ 2 / 2 + z₂ ^ 2 / 2) := by
  simp_rw [Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (z₁ * x)) (fun y : ℝ => Complex.exp (z₂ * y))]
  have h1 := complexMGF_id_gaussianReal (μ := 0) (v := 1) z₁
  have h2 := complexMGF_id_gaussianReal (μ := 0) (v := 1) z₂
  simp only [complexMGF, id] at h1 h2
  rw [h1, h2]; push_cast; simp

/-- The lifted Gaussian pair `(G, μ₃ G + τ Z)`, `τ = √(μ₄ - 1 - μ₃²)`, has transform
`exp(E U²/2)` for the lift row `U = sW + r(W² - 1)`. -/
theorem lift_gaussian_row {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (s r : ℂ) :
    ∫ p : ℝ × ℝ, Complex.exp (s * p.1 + r * (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * p.1 +
        ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ) : ℂ)
          * p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) := by
  set m3 := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m4 := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  have hτ : 0 ≤ m4 - 1 - m3 ^ 2 := by have := lift_cov_nonneg weights; linarith
  set τ := Real.sqrt (m4 - 1 - m3 ^ 2)
  have hτ2 : (τ : ℂ) ^ 2 = ((m4 - 1 - m3 ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hτ]
  have e : ∀ p : ℝ × ℝ, s * (p.1 : ℂ) + r * ((m3 : ℂ) * p.1 + (τ : ℂ) * p.2) =
      (s + r * m3) * p.1 + (r * τ) * p.2 := fun p => by ring
  simp_rw [e]
  rw [gaussian_pair_mgf, lifted_second_moment weights hB]
  congr 1
  have : (r * τ) ^ 2 = r ^ 2 * ((m4 - 1 - m3 ^ 2 : ℝ) : ℂ) := by rw [mul_pow, hτ2]
  rw [this]; push_cast; ring

/-- Second-order perturbation of the exponential. -/
theorem exp_perturb (Q z z₀ : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp (Q + z) - Complex.exp Q * (1 + z₀)‖ ≤
      ‖Complex.exp Q‖ * (‖z‖ ^ 2 + ‖z - z₀‖) := by
  have e : Complex.exp (Q + z) - Complex.exp Q * (1 + z₀) =
      Complex.exp Q * ((Complex.exp z - 1 - z) + (z - z₀)) := by rw [Complex.exp_add]; ring
  rw [e, norm_mul]
  gcongr
  exact (norm_add_le _ _).trans (by gcongr; exact Complex.norm_exp_sub_one_sub_id_le hz)

theorem norm_lift_third_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (hB : 0 ≤ B) (s r : ℂ) {b : ℝ}
    (hsb : ‖s‖ * B + ‖r‖ * (B ^ 2 + 1) ≤ b) :
    ‖∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)‖ ≤ b ^ 3 := by
  have := norm_integral_le_of_norm_le_const (μ := (ν : Measure ℝ)) (C := b ^ 3)
    (f := fun w => liftRow B s r w ^ 3) (ae_of_all _ fun w => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_liftRow_le hB s r w).trans hsb) 3)
  simpa using this

/-- **(W6) for the lift.** The lifted fitted transform equals the Gaussian integral of the
lifted pair times the cubic polynomial `1 + Σ E Uᵢ³/6`, with error controlled by `Σ bᵢ³`, `Σ bᵢ⁴`. -/
theorem lifted_W6 {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {n : ℕ} (s r : Fin n → ℂ) (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖s i‖ * B + ‖r i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, Complex.exp (∑ i, liftRow B (s i) (r i) (w i)) ∂sample ν n) -
        (∏ i, ∫ p : ℝ × ℝ, Complex.exp (s i * p.1 + r i *
          (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * p.1 +
          ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ)
            : ℂ) * p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) *
        (1 + ∑ i, (∫ y, liftRow B (s i) (r i) y ^ 3 ∂(ν : Measure ℝ)) / 6)‖ ≤
      ‖∏ i, ∫ p : ℝ × ℝ, Complex.exp (s i * p.1 + r i *
          (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * p.1 +
          ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ)
            : ℂ) * p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) := by
  obtain ⟨err, hexp, herr⟩ := lifted_log_expansion weights hB s r b hb hsb
  simp_rw [lift_gaussian_row weights hB]
  rw [← Complex.exp_sum, hexp]
  set Q := ∑ i, (∫ y, liftRow B (s i) (r i) y ^ 2 ∂(ν : Measure ℝ)) / 2
  set z₀ := ∑ i, (∫ y, liftRow B (s i) (r i) y ^ 3 ∂(ν : Measure ℝ)) / 6
  have hsplit : ∑ i, ((∫ y, liftRow B (s i) (r i) y ^ 2 ∂(ν : Measure ℝ)) / 2 +
      (∫ y, liftRow B (s i) (r i) y ^ 3 ∂(ν : Measure ℝ)) / 6) + err = Q + (z₀ + err) := by
    rw [Finset.sum_add_distrib]; ring
  have hQ : ∑ i, (∫ y, liftRow B (s i) (r i) y ^ 2 ∂(ν : Measure ℝ)) / 2 = Q := rfl
  rw [hsplit]
  have hz0 : ‖z₀‖ ≤ (∑ i, b i ^ 3) / 6 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_div]
    have h6 : ‖(6:ℂ)‖ = 6 := by simp
    rw [h6]
    gcongr
    exact norm_lift_third_le hB _ _ (hsb i)
  have hz : ‖z₀ + err‖ ≤ (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 :=
    (norm_add_le _ _).trans (add_le_add hz0 herr)
  refine (exp_perturb Q (z₀ + err) z₀ (hz.trans hsmall)).trans ?_
  have : z₀ + err - z₀ = err := by ring
  rw [this]
  gcongr

end Section811
end OrdinaryWildThreeHalves
