/-
  §8.12, the covariance perturbation with a first-order term linear in `Δ = Σ₁ - Σ₀`:
  `P(N(Σ₀ + Δ) ≥ u) - P(N(Σ₀) ≥ u) = ½ Σⱼₗ Δⱼₗ H̄ⱼₗ + O(τ₀²)`, where `H̄` depends only on `Σ₀`,
  `τ₀` and `u` (`cov_perturb_lin`). This is the paper's `C_t(E)` term.
-/
import SelfNormalized.Section812CovLaw

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {k : ℕ}

/-- Quadratic form of a matrix. -/
def qfm (M : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : ℝ := ∑ j, ∑ l, u j * u l * M j l

theorem secondTerm_expand (lam : ℝ) (u : Fin k → ℝ) (Dm : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin k → ℝ) :
    secondTerm lam u Dm x = ∑ j, ∑ l, (∑ a, Dm j a * Dm l a) *
      fderiv ℝ (fderiv ℝ (sOrth lam u)) x (Pi.single l 1) (Pi.single j 1) := by
  classical
  unfold secondTerm
  have hcol : ∀ a, matCLM Dm (Pi.single a 1) = ∑ j, Dm j a • (Pi.single j (1 : ℝ) : Fin k → ℝ) :=
    fun a => by
      rw [matCLM_apply]; ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  simp_rw [iteratedFDeriv_two_apply, hcol, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

/-- The rows' covariance as `BBᵀ + DDᵀ + λI` from matrix identities. -/
theorem qf_split (Bm Dm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (h : S = Bm * Bm.transpose + Dm * Dm.transpose + lam • (1 : Matrix (Fin k) (Fin k) ℝ))
    (u : Fin k → ℝ) :
    qfm S u = ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * Dm j l) ^ 2 + lam * ∑ j, u j ^ 2 := by
  classical
  subst h
  have hsq : ∀ (C : Matrix (Fin k) (Fin k) ℝ), ∑ l, (∑ j, u j * C j l) ^ 2 =
      ∑ j, ∑ m, u j * u m * (C * C.transpose) j m := fun C => by
    calc ∑ l, (∑ j, u j * C j l) ^ 2 = ∑ l, ∑ j, ∑ m, u j * C j l * (u m * C m l) := by
          simp only [sq, Finset.sum_mul_sum]
      _ = ∑ j, ∑ m, ∑ l, u j * C j l * (u m * C m l) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun l _ => by ring
  rw [hsq Bm, hsq Dm]
  simp only [qfm, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Operator bound for a symmetric square root: `‖D‖ ≤ √(c k)` when `DDᵀ ≤ c I`. -/
theorem matCLM_norm_le (Dm : Matrix (Fin k) (Fin k) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ξ : Fin k → ℝ, ∑ l, (∑ j, ξ j * Dm j l) ^ 2 ≤ c * ∑ j, ξ j ^ 2)
    (hsym : ∀ j l, Dm j l = Dm l j) :
    ‖matCLM Dm‖ ≤ √(c * k) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ => ?_
  rw [matCLM_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have hj : (Matrix.mulVec Dm ξ j) ^ 2 ≤ c * ∑ i, ξ i ^ 2 := by
    refine le_trans ?_ (h ξ)
    have : Matrix.mulVec Dm ξ j = ∑ i, ξ i * Dm i j := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym j i]; ring
    rw [this]
    exact Finset.single_le_sum (f := fun l => (∑ i, ξ i * Dm i l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hs : ∑ i, ξ i ^ 2 ≤ k * ‖ξ‖ ^ 2 := by
    calc ∑ i, ξ i ^ 2 ≤ ∑ _i : Fin k, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm ξ i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (ξ i), sq_abs (ξ i)]
      _ = k * ‖ξ‖ ^ 2 := by simp
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  rw [show √(c * k) * ‖ξ‖ = √(c * k * ‖ξ‖ ^ 2) by
    rw [Real.sqrt_mul' (c * k) (sq_nonneg ‖ξ‖), Real.sqrt_sq (norm_nonneg _)]]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

theorem sOrth_d2 {lam : ℝ} (hl : 0 < lam) (u x : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ 2 (sOrth lam u) x‖ ≤ (3 * k / √lam) ^ 2 := by
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  rw [sOrth_eq hl u]
  refine (prod4_iter_bound Finset.univ _ _ 2 (by norm_num) x).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ 2
  have hL : ∀ j : Fin k, ‖(1 / √lam) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) j‖ ≤ 1 / √lam := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / √lam)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (by positivity)
  calc ∑ j : Fin k, 3 * ‖(1 / √lam) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => ℝ) j‖ ≤ ∑ _j : Fin k, 3 * (1 / √lam) :=
        Finset.sum_le_sum fun j _ => by linarith [hL j]
    _ = 3 * k / √lam := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Second partial derivative `∂ₗ∂ⱼ` of the smoothed orthant function. -/
def hessPt (lam : ℝ) (u : Fin k → ℝ) (j l : Fin k) (x : Fin k → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 (sOrth lam u) x ![Pi.single l 1, Pi.single j 1]

theorem hessPt_continuous {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (j l : Fin k) :
    Continuous (hessPt lam u j l) := by
  have hc := (sOrth_contDiff hl u).continuous_iteratedFDeriv (m := 2)
    (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))
  exact (continuous_eval_const _).comp hc

theorem hessPt_abs {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (j l : Fin k) (x : Fin k → ℝ) :
    |hessPt lam u j l x| ≤ (3 * k / √lam) ^ 2 := by
  classical
  unfold hessPt
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 (sOrth lam u) x).le_opNorm _).trans ?_
  have hp : ∏ i : Fin 2, ‖(![Pi.single l 1, Pi.single j 1] : Fin 2 → Fin k → ℝ) i‖ ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    have h1 : ∀ m : Fin k, ‖(Pi.single m 1 : Fin k → ℝ)‖ ≤ 1 := fun m => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases h : i = m
      · subst h; simp
      · simp [Pi.single_apply, h]
    fin_cases i
    · exact h1 l
    · exact h1 j
  calc ‖iteratedFDeriv ℝ 2 (sOrth lam u) x‖ * _ ≤ (3 * k / √lam) ^ 2 * 1 :=
        mul_le_mul (sOrth_d2 hl u x) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (by positivity)
    _ = _ := mul_one _

/-- The averaged Hessian `H̄ⱼₗ = E ∂ⱼ∂ₗ s(B Y)` at the base covariance. -/
def hessE (lam : ℝ) (u : Fin k → ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) (j l : Fin k) : ℝ :=
  ∫ y, hessPt lam u j l (Matrix.mulVec Bm y) ∂(stdPi (Fin k))

theorem hessE_abs {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ)
    (j l : Fin k) : |hessE lam u Bm j l| ≤ (3 * k / √lam) ^ 2 := by
  have := norm_integral_le_of_norm_le_const (μ := stdPi (Fin k)) (C := (3 * k / √lam) ^ 2)
    (f := fun y => hessPt lam u j l (Matrix.mulVec Bm y))
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hessPt_abs hl u j l _)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

theorem secondTerm_sub (lam : ℝ) (u : Fin k → ℝ) (D₀ D₁ Δ : Matrix (Fin k) (Fin k) ℝ)
    (hΔ : ∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l) (x : Fin k → ℝ) :
    secondTerm lam u D₁ x - secondTerm lam u D₀ x = ∑ j, ∑ l, Δ j l * hessPt lam u j l x := by
  rw [secondTerm_expand, secondTerm_expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hΔ j l, hessPt, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- **Linearized covariance perturbation.** Orthant probabilities of the two row-form Gaussian
vectors differ by `½ Σⱼₗ Δⱼₗ H̄ⱼₗ` with `Δ = D₁D₁ᵀ - D₀D₀ᵀ` and `H̄` computed at the base
`B`, up to `3k⁴ (3k/√λ)⁴ (‖D₀‖⁴ + ‖D₁‖⁴)`. -/
theorem cov_perturb_lin {n : ℕ} (a₀ b₀ a₁ b₁ : Fin n → Fin k → ℝ)
    (Bm D₀ D₁ Δ : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (h₀ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₀ i j) ^ 2 + (∑ j, u j * b₀ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₀ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (h₁ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₁ i j) ^ 2 + (∑ j, u j * b₁ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (hΔ : ∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l)
    (u : Fin k → ℝ) :
    |(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, u j ≤ rowVec a₁ b₁ x j} -
        (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, u j ≤ rowVec a₀ b₀ x j} -
        (∑ j, ∑ l, Δ j l * hessE lam u Bm j l) / 2| ≤
      (3 * k / √lam) ^ 4 * (‖matCLM D₀‖ ^ 4 + ‖matCLM D₁‖ ^ 4) * (3 * (k : ℝ) ^ 4) := by
  have h := cov_perturb a₀ b₀ a₁ b₁ Bm D₀ D₁ hl h₀ h₁ u
  have hint : ∀ j l, Integrable (fun y => hessPt lam u j l (Matrix.mulVec Bm y))
      (stdPi (Fin k)) := fun j l =>
    Integrable.mono' (integrable_const ((3 * k / √lam) ^ 2))
      ((hessPt_continuous hl u j l).comp
        (Matrix.mulVecLin Bm).continuous_of_finiteDimensional |>.aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hessPt_abs hl u j l _)
  have e : (∫ y, (secondTerm lam u D₁ (Matrix.mulVec Bm y) -
      secondTerm lam u D₀ (Matrix.mulVec Bm y)) ∂(stdPi (Fin k))) =
      ∑ j, ∑ l, Δ j l * hessE lam u Bm j l := by
    simp_rw [secondTerm_sub lam u D₀ D₁ Δ hΔ]
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => (hint j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun l _ => (hint j l).const_mul _]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rwa [e] at h

end Section811
end OrdinaryWildThreeHalves
