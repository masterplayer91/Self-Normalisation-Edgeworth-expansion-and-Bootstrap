/-
  §8.12, Gaussian interpolation, step 3: dimension-free covariance perturbation of the full
  Gaussian max CDF. If `A₁A₁ᵀ = B₁B₁ᵀ + λI` and `A₀A₀ᵀ = B₀B₀ᵀ + λI` with `Δ = B₁B₁ᵀ - B₀B₀ᵀ`, then
  `G_{A₁}(s) - G_{A₀}(s) = ½ Σⱼₗ Δⱼₗ H̄ⱼₗ + O(B)`, where `B` bounds the second interpolation
  derivative `¼ Σ Δ Δ E ∂⁴` (a `W1`-type sum, no dimension factor).
-/
import SelfNormalized.Section812Interp
import SelfNormalized.Section812Target
import SelfNormalized.Section812CovLin

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {m : ℕ}

theorem sOrth_swap (lam s : ℝ) (x : Fin (m + 1) → ℝ) :
    sOrth lam (-x) (s • ones (m + 1)) = sOrth lam (-(s • ones (m + 1))) x := by
  unfold sOrth
  refine Finset.prod_congr rfl fun j _ => congrArg Φc ?_
  simp [ones]; ring

theorem interp_one (f : (Fin (m + 1) → ℝ) → ℝ) (c : Fin (m + 1) → ℝ)
    (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    interp f c D₁ D₀ 1 = ∫ y, f (c + Matrix.mulVec D₁ y) ∂(stdPi (Fin (m + 1))) := by
  unfold interp ipath
  simp only [Real.sqrt_one, one_smul, sub_self, Real.sqrt_zero, zero_smul, add_zero]
  rw [integral_fun_fst (f := fun y => f (c + Matrix.mulVec D₁ y)), measureReal_univ_eq_one,
    one_smul]

theorem interp_zero (f : (Fin (m + 1) → ℝ) → ℝ) (c : Fin (m + 1) → ℝ)
    (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    interp f c D₁ D₀ 0 = ∫ y, f (c + Matrix.mulVec D₀ y) ∂(stdPi (Fin (m + 1))) := by
  unfold interp ipath
  simp only [Real.sqrt_zero, zero_smul, add_zero, sub_zero, Real.sqrt_one, one_smul]
  rw [integral_fun_snd (f := fun y => f (c + Matrix.mulVec D₀ y)), measureReal_univ_eq_one,
    one_smul]

/-- `G_A(s)` as the interpolation endpoint `E f(B y)` with `f = sOrth λ (-s·1)`. -/
theorem gaussMax_as_endpoint (A Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) (s : ℝ) :
    gaussianMaxCDF A s =
      ∫ y, sOrth lam (-(s • ones (m + 1))) (0 + Matrix.mulVec Bm y) ∂(stdPi (Fin (m + 1))) := by
  rw [gaussMax_smooth A Bm hl hcov s]
  simp_rw [zero_add, sOrth_swap]

/-- The second-order density of the smoothed orthant is the `Δ`-contracted Hessian. -/
theorem interpG_sOrth (lam : ℝ) (u : Fin (m + 1) → ℝ)
    (D₁ D₀ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hΔ : ∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l) (x : Fin (m + 1) → ℝ) :
    interpG (sOrth lam u) D₁ D₀ x = (∑ j, ∑ l, Δ j l * hessPt lam u j l x) / 2 := by
  have hst : ∀ Dm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      ∑ a, fderiv ℝ (fderiv ℝ (sOrth lam u)) x (Matrix.mulVec Dm (Pi.single a 1))
        (Matrix.mulVec Dm (Pi.single a 1)) = secondTerm lam u Dm x := fun Dm => by
    unfold secondTerm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iteratedFDeriv_two_apply]; rfl
  unfold interpG
  rw [Finset.sum_sub_distrib, hst, hst, secondTerm_expand, secondTerm_expand,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_mul, hΔ j l]
  unfold hessPt
  rw [iteratedFDeriv_two_apply]; rfl

theorem hessPt_integrable {lam : ℝ} (hl : 0 < lam) (u : Fin (m + 1) → ℝ) (j l : Fin (m + 1))
    (Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Integrable (fun y => hessPt lam u j l (Matrix.mulVec Bm y)) (stdPi (Fin (m + 1))) := by
  refine Integrable.mono' (integrable_const ((3 * (m + 1 : ℕ) / √lam) ^ 2))
    ((hessPt_continuous hl u j l).comp (matCLM Bm).continuous
      |>.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]; exact hessPt_abs hl u j l _

theorem pow_le_max_pow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≤ 4) : a ^ n ≤ (max 1 a) ^ 4 :=
  (pow_le_pow_left₀ ha (le_max_right 1 a) n).trans
    (pow_le_pow_right₀ (le_max_left 1 a) hn)

/-- **Dimension-free covariance perturbation of the Gaussian max CDF.** -/
theorem gaussMax_cov_second (A₁ A₀ B₁ B₀ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {lam Bd : ℝ}
    (hl : 0 < lam)
    (hcov₁ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A₁ j l) ^ 2 =
      ∑ l, (∑ j, r j * B₁ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A₀ j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (hΔ : ∀ j l, ∑ a, B₁ j a * B₁ l a - ∑ a, B₀ j a * B₀ l a = Δ j l) (s : ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG (sOrth lam (-(s • ones (m + 1)))) B₁ B₀) 0 B₁ B₀ t q ∂(P2k m)| ≤ Bd) :
    |gaussianMaxCDF A₁ s - gaussianMaxCDF A₀ s -
      (∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2| ≤ Bd / 2 := by
  set u := -(s • ones (m + 1))
  have hK : ∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n (sOrth lam u) x‖ ≤ (max 1 (3 * (m + 1 : ℕ) / √lam)) ^ 4 :=
    fun n hn x => (sOrth_dm hl u x n hn).trans (pow_le_max_pow (by positivity) hn)
  have h := interp_second_smooth (sOrth lam u) (sOrth_contDiff hl u) hK 0 B₁ B₀ hB
  have e1 : gaussianMaxCDF A₁ s = interp (sOrth lam u) 0 B₁ B₀ 1 := by
    rw [interp_one, gaussMax_as_endpoint A₁ B₁ hl hcov₁ s]
  have e0 : gaussianMaxCDF A₀ s = interp (sOrth lam u) 0 B₁ B₀ 0 := by
    rw [interp_zero, gaussMax_as_endpoint A₀ B₀ hl hcov₀ s]
  have eg : interp (interpG (sOrth lam u) B₁ B₀) 0 B₁ B₀ 0 =
      (∑ j, ∑ l, Δ j l * hessE lam u B₀ j l) / 2 := by
    rw [interp_zero]
    simp_rw [interpG_sOrth lam u B₁ B₀ Δ hΔ, zero_add]
    rw [integral_div, integral_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ =>
      (hessPt_integrable hl u j l B₀).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun l _ => (hessPt_integrable hl u j l B₀).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]; rfl
  rw [e1, e0, ← eg]; exact h

end Section811
end OrdinaryWildThreeHalves
