/-
  §8.12, the per-intersection moved weight: the Edgeworth orthant mass of the lifted Gaussian at the
  resampled covariance splits as (Gaussian orthant at the base covariance) + ½ΣΔH̄ (covariance term)
  + edgeCorr (cubic Edgeworth term), up to the covariance remainder.
-/
import SelfNormalized.Section812Target
import SelfNormalized.Section812EdgeLip
import SelfNormalized.Section811EdgeNoise

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- Edgeworth density `1 + Σ rowWeight` splits the orthant mass into Gaussian mass + `edgeCorr`. -/
theorem edge_split (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n) (t : Fin k → ℝ) :
    ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, t j ≤ gaussVec ν A R x j} +
        edgeCorr (fun i j => A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)
          (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i) (edgeκ ν) t := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  set S := gaussVec ν A R ⁻¹' orthant t
  have hS : MeasurableSet S := (gaussVec_measurable ν A R) (orthant_set_measurable id measurable_id t)
  have hρ : Integrable (edgeρ ν) P₂ := (edgeρ_memLp (ν := ν) (n := n)).integrable one_le_two
  have hW : Integrable (fun x : Fin n → ℝ × ℝ => ∑ i, rowWeight (edgeκ ν) (x i)) P₂ := by
    have := hρ.sub (integrable_const (1 : ℝ))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [edgeρ]
  rw [← integral_indicator hS]
  have e : S.indicator (edgeρ ν) = fun x => S.indicator 1 x +
      (∑ i, rowWeight (edgeκ ν) (x i)) * S.indicator 1 x := funext fun x => by
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx, edgeρ]
    · simp [Set.indicator_of_not_mem hx]
  have h1 : Integrable (S.indicator (1 : (Fin n → ℝ × ℝ) → ℝ)) P₂ :=
    (integrable_const (1 : ℝ)).indicator hS
  have h2 : Integrable (fun x => (∑ i, rowWeight (edgeκ ν) (x i)) *
      S.indicator (1 : (Fin n → ℝ × ℝ) → ℝ) x) P₂ :=
    hW.mul_of_top_left ((memLp_top_const (1 : ℝ)).indicator hS)
  rw [e, integral_add h1 h2]
  congr 1
  · rw [integral_indicator_one hS]; rfl
  · unfold edgeCorr
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [S]
    rw [← gaussVec_eq_rowVec]
    rfl

/-- **Per-intersection weight expansion.** The Edgeworth orthant mass of the lifted vector with
rows `A, R` equals the base Gaussian orthant mass, plus the linear covariance term `½ΣΔH̄`, plus
the cubic Edgeworth term, up to `3k⁴(3k/√λ)⁴(‖D₀‖⁴ + ‖D₁‖⁴)`. -/
theorem edge_weight_expand (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (a₀ b₀ : Fin n → Fin k → ℝ) (Bm D₀ D₁ Δ : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (h₀ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₀ i j) ^ 2 + (∑ j, u j * b₀ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₀ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (h₁ : ∀ u : Fin k → ℝ, qf (liftCov ν A R) u =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (hΔ : ∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l) (t : Fin k → ℝ) :
    |(∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) -
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, t j ≤ rowVec a₀ b₀ x j} -
      (∑ j, ∑ l, Δ j l * hessE lam t Bm j l) / 2 -
      edgeCorr (fun i j => A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)
          (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i) (edgeκ ν) t| ≤
      (3 * k / √lam) ^ 4 * (‖matCLM D₀‖ ^ 4 + ‖matCLM D₁‖ ^ 4) * (3 * (k : ℝ) ^ 4) := by
  rw [edge_split]
  have h₁' : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * (fun i j => A j i +
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i) i j) ^ 2 + (∑ j, u j * (fun i j =>
      Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) *
        R j i) i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2 :=
    fun u => by rw [← h₁ u, qf_liftCov_rows ν A R hσ u]
  have := cov_perturb_lin a₀ b₀ _ _ Bm D₀ D₁ Δ hl h₀ h₁' hΔ t
  have e : {x : Fin n → ℝ × ℝ | ∀ j, t j ≤ gaussVec ν A R x j} =
      {x | ∀ j, t j ≤ rowVec (fun i j => A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)
        (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
          (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i) x j} := by
    ext x; simp only [mem_setOf_eq, gaussVec_eq_rowVec]
  rw [e]
  convert this using 2
  ring

/-- **Moving the first-order correction into the threshold** (abstract form of the inner
comparison). If `R(s) = G(s) + C(s)` up to `Ea`, `C` is `L`-Lipschitz, and `G` is the smooth
Gaussian target, then `R(s) = G(s + h)` with `h = C(t)/G'(t)`. -/
theorem retained_shift {k : ℕ} (A Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t Ea L : ℝ} (C : ℝ → ℝ)
    (hf : 0 < gt lam Bm t) (s Rs : ℝ) (ha : |Rs - gaussianMaxCDF A s - C s| ≤ Ea)
    (hC : |C s - C t| ≤ L * |s - t|) :
    |Rs - gaussianMaxCDF A (s + C t / gt lam Bm t)| ≤ Ea + L * |s - t| +
      (3 * k / √lam) ^ 2 * (|s - t| + |C t| / gt lam Bm t) * (|C t| / gt lam Bm t) := by
  have hm := gauss_shift_match A Bm hl hcov (C := C t) hf s
  calc |Rs - gaussianMaxCDF A (s + C t / gt lam Bm t)|
      = |(Rs - gaussianMaxCDF A s - C s) + (C s - C t) +
          (gaussianMaxCDF A s + C t - gaussianMaxCDF A (s + C t / gt lam Bm t))| := by ring_nf
    _ ≤ |Rs - gaussianMaxCDF A s - C s| + |C s - C t| +
          |gaussianMaxCDF A s + C t - gaussianMaxCDF A (s + C t / gt lam Bm t)| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := add_le_add (add_le_add ha hC) hm

theorem sOrth_shift {k : ℕ} (lam : ℝ) (u u' : Fin k → ℝ) :
    sOrth lam u' = fun v => sOrth lam u (v - (u' - u)) := funext fun v => by
  unfold sOrth
  refine Finset.prod_congr rfl fun j _ => congrArg Φc ?_
  simp only [Pi.sub_apply]; ring

/-- The second derivative of `sOrth` is Lipschitz in the base point. -/
theorem sOrth_d2_lip {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u a b : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ 2 (sOrth lam u) a - iteratedFDeriv ℝ 2 (sOrth lam u) b‖ ≤
      (3 * k / √lam) ^ 3 * ‖a - b‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (sOrth lam u)) :=
    (sOrth_contDiff hl u).differentiable_iteratedFDeriv (by exact_mod_cast (by norm_num : 2 < 4))
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x)
    (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact sOrth_dm hl u x 3 (by norm_num))
    (mem_univ b) (mem_univ a)

theorem hessPt_thr_lip {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u u' : Fin k → ℝ) (j l : Fin k)
    (x : Fin k → ℝ) :
    |hessPt lam u' j l x - hessPt lam u j l x| ≤ (3 * k / √lam) ^ 3 * ‖u' - u‖ := by
  classical
  unfold hessPt
  rw [sOrth_shift lam u u', iteratedFDeriv_comp_sub, ← Real.norm_eq_abs,
    ← ContinuousMultilinearMap.sub_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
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
  have := sOrth_d2_lip hl u (x - (u' - u)) x
  rw [show x - (u' - u) - x = -(u' - u) by abel, norm_neg] at this
  calc _ ≤ ((3 * k / √lam) ^ 3 * ‖u' - u‖) * 1 :=
        mul_le_mul this hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem hessE_thr_lip {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u u' : Fin k → ℝ)
    (Bm : Matrix (Fin k) (Fin k) ℝ) (j l : Fin k) :
    |hessE lam u' Bm j l - hessE lam u Bm j l| ≤ (3 * k / √lam) ^ 3 * ‖u' - u‖ := by
  have hint : ∀ u, Integrable (fun y => hessPt lam u j l (Matrix.mulVec Bm y))
      (stdPi (Fin k)) := fun u =>
    Integrable.mono' (integrable_const ((3 * k / √lam) ^ 2))
      ((hessPt_continuous hl u j l).comp
        (Matrix.mulVecLin Bm).continuous_of_finiteDimensional |>.aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hessPt_abs hl u j l _)
  unfold hessE
  rw [← integral_sub (hint u') (hint u)]
  have := norm_integral_le_of_norm_le_const (μ := stdPi (Fin k))
    (C := (3 * k / √lam) ^ 3 * ‖u' - u‖)
    (f := fun y => hessPt lam u' j l (Matrix.mulVec Bm y) - hessPt lam u j l (Matrix.mulVec Bm y))
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hessPt_thr_lip hl u u' j l _)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

end Section811
end OrdinaryWildThreeHalves
