/-
  §8.12, square-root factors for the covariance bookkeeping: a symmetric matrix with nonnegative
  quadratic form is `DDᵀ` with `D` symmetric (`psd_factor`), used for the base `BBᵀ = S₀ - (λ+τ₀)I`
  and the perturbation `D₁D₁ᵀ = τ₀I + Δ`.
-/
import SelfNormalized.Section812Assemble

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {k : ℕ}

/-- **Symmetric square root.** -/
theorem psd_factor (M : Matrix (Fin k) (Fin k) ℝ) (hsym : ∀ j m, M j m = M m j)
    (hpos : ∀ u, 0 ≤ quadM M u) :
    ∃ D : Matrix (Fin k) (Fin k) ℝ, (∀ j l, D j l = D l j) ∧
      (∀ j l, ∑ a, D j a * D l a = M j l) ∧
      (∀ u : Fin k → ℝ, ∑ l, (∑ j, u j * D j l) ^ 2 = quadM M u) := by
  classical
  have hS : M.PosSemidef := by
    refine ⟨?_, fun x => ?_⟩
    · ext j m; simp only [Matrix.conjTranspose_apply, star_trivial]; exact hsym m j
    · have e : dotProduct (star x) (M.mulVec x) = quadM M x := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, quadM, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      rw [e]; exact hpos x
  have hsq : ∀ j l, hS.sqrt j l = hS.sqrt l j := fun j l => by
    have := hS.posSemidef_sqrt.1.apply l j
    simpa using this
  have hmul := hS.sqrt_mul_self
  have hM : ∀ j m, M j m = ∑ l, hS.sqrt j l * hS.sqrt l m := fun j m => by
    rw [← Matrix.mul_apply, hmul]
  refine ⟨hS.sqrt, hsq, fun j l => ?_, fun u => ?_⟩
  · rw [hM j l]; exact Finset.sum_congr rfl fun a _ => by rw [hsq a l]
  · simp only [sq_lin, quadM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hM j m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsq l m]

theorem quadM_sub_smul (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : Fin k → ℝ) :
    quadM (fun j m => M j m - c * (if j = m then 1 else 0)) u = quadM M u - c * ∑ j, u j ^ 2 := by
  classical
  simp only [quadM, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Base/perturbation factorization.** For a base covariance `S₀ ≥ (λ+τ₀)I` and a perturbation
`Δ` with `τ₀I + Δ ≥ 0`, there are `B`, `D₀ = √τ₀ I`, `D₁` with `S₀ = BBᵀ + D₀D₀ᵀ + λI`,
`S₀ + Δ = BBᵀ + D₁D₁ᵀ + λI` and `D₁D₁ᵀ - D₀D₀ᵀ = Δ`. -/
theorem base_pert_factor (S₀ Δ : Matrix (Fin k) (Fin k) ℝ) (h0 : ∀ j m, S₀ j m = S₀ m j)
    (hΔs : ∀ j m, Δ j m = Δ m j) {lam τ₀ : ℝ} (hτ : 0 ≤ τ₀)
    (hlo : ∀ u, (lam + τ₀) * ∑ j, u j ^ 2 ≤ quadM S₀ u)
    (hpert : ∀ u, 0 ≤ τ₀ * ∑ j, u j ^ 2 + quadM Δ u) :
    ∃ Bm D₀ D₁ : Matrix (Fin k) (Fin k) ℝ,
      (∀ u, quadM S₀ u = ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₀ j l) ^ 2 +
        lam * ∑ j, u j ^ 2) ∧
      (∀ u, quadM S₀ u + quadM Δ u = ∑ l, (∑ j, u j * Bm j l) ^ 2 +
        ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2) ∧
      (∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l) ∧
      ‖matCLM D₀‖ ≤ √τ₀ ∧
      (∀ j l, D₁ j l = D₁ l j) := by
  classical
  obtain ⟨Bm, -, -, hB⟩ := psd_factor (fun j m => S₀ j m - (lam + τ₀) * (if j = m then 1 else 0))
    (fun j m => by
      by_cases h : j = m
      · subst h; rfl
      · simp [h, Ne.symm h, h0 j m])
    (fun u => by rw [quadM_sub_smul]; linarith [hlo u])
  obtain ⟨D₁, hD₁s, hD₁, hD₁q⟩ := psd_factor (fun j m => Δ j m + τ₀ * (if j = m then 1 else 0))
    (fun j m => by
      by_cases h : j = m
      · subst h; rfl
      · simp [h, Ne.symm h, hΔs j m])
    (fun u => by
      have := quadM_sub_smul Δ (-τ₀) u
      simp only [neg_mul, sub_neg_eq_add] at this
      rw [this]; linarith [hpert u])
  set D₀ : Matrix (Fin k) (Fin k) ℝ := fun j l => √τ₀ * (if j = l then 1 else 0)
  have hD₀q : ∀ u : Fin k → ℝ, ∑ l, (∑ j, u j * D₀ j l) ^ 2 = τ₀ * ∑ j, u j ^ 2 := fun u => by
    simp only [D₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt hτ]; ring
  have hD₀ : ∀ j l, ∑ a, D₀ j a * D₀ l a = τ₀ * (if j = l then 1 else 0) := fun j l => by
    simp only [D₀]
    by_cases h : j = l
    · subst h
      simp only [if_true]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [Real.mul_self_sqrt hτ]
    · simp only [h, if_false, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : j = a
      · subst ha; simp [Ne.symm h]
      · simp [ha]
  refine ⟨Bm, D₀, D₁, fun u => ?_, fun u => ?_, fun j l => ?_, ?_, hD₁s⟩
  · rw [hB, quadM_sub_smul, hD₀q]; ring
  · rw [hB, quadM_sub_smul, hD₁q]
    have := quadM_sub_smul Δ (-τ₀) u
    simp only [neg_mul, sub_neg_eq_add] at this
    rw [this]; ring
  · rw [hD₁, hD₀]; ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ => ?_
    rw [matCLM_apply]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have : Matrix.mulVec D₀ ξ j = √τ₀ * ξ j := by
      simp only [Matrix.mulVec, dotProduct, D₀, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ j) (Real.sqrt_nonneg _)

end Section811
end OrdinaryWildThreeHalves
