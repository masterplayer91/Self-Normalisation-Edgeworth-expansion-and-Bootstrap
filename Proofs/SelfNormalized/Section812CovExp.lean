/-
  §8.12, second-order Gaussian expansion of a smooth function:
  `E f(x + D ξ) = f(x) + ½ Σₐ D²f(x)(D eₐ, D eₐ) + R`, `|R| ≤ 3 M ‖D‖⁴ |ι|⁴`,
  for `ξ ~ N(0, I)` and `‖D⁴ f‖ ≤ M` (`gauss_expand`). The first- and third-order terms vanish by
  symmetry; the second-order one by `E ξₐ ξ_b = δₐ_b`.
-/
import SelfNormalized.Section812GaussMom

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clm_expand (Dl : (ι → ℝ) →L[ℝ] (ι → ℝ)) (ξ : ι → ℝ) :
    Dl ξ = ∑ a, ξ a • Dl (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single ξ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show Pi.single a (ξ a) = ξ a • (Pi.single a (1 : ℝ) : ι → ℝ) by
    ext j; simp [Pi.single_apply], map_smul]

theorem multilin_neg {k : ℕ} (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → ℝ) ℝ)
    (v : ι → ℝ) : g (fun _ => -v) = (-1) ^ k * g (fun _ => v) := by
  have := g.map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => v)
  simp only [neg_one_smul, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact this

theorem multilin_bound {k : ℕ} (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → ℝ) ℝ)
    (Dl : (ι → ℝ) →L[ℝ] (ι → ℝ)) (ξ : ι → ℝ) :
    ‖g (fun _ => Dl ξ)‖ ≤ ‖g‖ * ‖Dl‖ ^ k * ‖ξ‖ ^ k := by
  calc ‖g (fun _ => Dl ξ)‖ ≤ ‖g‖ * ∏ _i : Fin k, ‖Dl ξ‖ := g.le_opNorm _
    _ = ‖g‖ * ‖Dl ξ‖ ^ k := by simp
    _ ≤ ‖g‖ * (‖Dl‖ * ‖ξ‖) ^ k := by gcongr; exact Dl.le_opNorm ξ
    _ = ‖g‖ * ‖Dl‖ ^ k * ‖ξ‖ ^ k := by ring

theorem multilin_integrable {k : ℕ} (hk : k ≤ 4)
    (g : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → ℝ) ℝ) (Dl : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    Integrable (fun ξ => g (fun _ => Dl ξ)) (stdPi ι) := by
  refine Integrable.mono' ((normpow_integrable k hk).const_mul (‖g‖ * ‖Dl‖ ^ k))
    ((g.cont.comp (continuous_pi fun _ => Dl.continuous)).aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  exact multilin_bound g Dl ξ

/-- **Second-order Gaussian expansion.** -/
theorem gauss_expand (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 4 f) {K M : ℝ}
    (hK : ∀ v, |f v| ≤ K) (hM : ∀ v, ‖iteratedFDeriv ℝ 4 f v‖ ≤ M) (x : ι → ℝ)
    (Dl : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    |∫ ξ, f (x + Dl ξ) ∂(stdPi ι) - f x -
        (∑ a, fderiv ℝ (fderiv ℝ f) x (Dl (Pi.single a 1)) (Dl (Pi.single a 1))) / 2| ≤
      M * ‖Dl‖ ^ 4 * (3 * (Fintype.card ι : ℝ) ^ 4) := by
  set h : (ι → ℝ) → ℝ := fun v => f (x + v)
  have hh : ContDiff ℝ 4 h := hf.comp (contDiff_const.add contDiff_id)
  have hhM : ∀ v, ‖iteratedFDeriv ℝ 4 h v‖ ≤ M := fun v => by
    simp only [h]; rw [iteratedFDeriv_comp_add_left]; exact hM _
  have hD : ∀ k, iteratedFDeriv ℝ k h 0 = iteratedFDeriv ℝ k f x := fun k => by
    simp only [h]; rw [iteratedFDeriv_comp_add_left, add_zero]
  set T : ℕ → (ι → ℝ) → ℝ := fun k ξ => iteratedFDeriv ℝ k f x (fun _ => Dl ξ)
  have hTi : ∀ k ≤ 4, Integrable (T k) (stdPi ι) := fun k hk =>
    multilin_integrable hk (iteratedFDeriv ℝ k f x) Dl
  have hodd : ∀ k, Odd k → ∫ ξ, T k ξ ∂(stdPi ι) = 0 := fun k hk =>
    odd_integral_zero _ fun ξ => by
      simp only [T, map_neg]; rw [multilin_neg, hk.neg_one_pow]; ring
  -- pointwise Taylor
  have hT : ∀ ξ, |f (x + Dl ξ) - (f x + T 1 ξ + T 2 ξ / 2 + T 3 ξ / 6)| ≤
      M * ‖Dl‖ ^ 4 * ‖ξ‖ ^ 4 := fun ξ => by
    have := ray_taylor4 h hh hhM (Dl ξ)
    simp only [hD, h, add_zero] at this
    refine this.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Dl.le_opNorm ξ) 4)
      ((norm_nonneg _).trans (hM x))
  -- second-order term
  set B := fderiv ℝ (fderiv ℝ f) x
  set w : ι → ι → ℝ := fun a => Dl (Pi.single a 1)
  have hmom : ∀ a b, Integrable (fun ξ : ι → ℝ => ξ a * ξ b) (stdPi ι) := fun a b => by
    refine Integrable.mono' (normpow_integrable 2 (by norm_num))
      (((continuous_apply a).mul (continuous_apply b)).aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (norm_le_pi_norm ξ a) (norm_le_pi_norm ξ b) (abs_nonneg _) (norm_nonneg _)
  have hT2 : ∀ ξ, T 2 ξ = ∑ a, ∑ b, ξ a * ξ b * B (w a) (w b) := fun ξ => by
    simp only [T, iteratedFDeriv_two_apply]
    rw [clm_expand Dl ξ]
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [w, B]; ring
  have hI2 : ∫ ξ, T 2 ξ ∂(stdPi ι) = ∑ a, B (w a) (w a) := by
    simp_rw [hT2]
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
      (hmom a b).mul_const _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun b _ => (hmom a b).mul_const _]
    simp_rw [integral_mul_const, coord_mom2]
    simp
  -- integrate
  have hfi : Integrable (fun ξ => f (x + Dl ξ)) (stdPi ι) := by
    refine Integrable.mono' (integrable_const K)
      ((hf.continuous.comp (continuous_const.add Dl.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs]; exact hK _
  have hPi : Integrable (fun ξ => f x + T 1 ξ + T 2 ξ / 2 + T 3 ξ / 6) (stdPi ι) :=
    (((integrable_const _).add (hTi 1 (by norm_num))).add
      ((hTi 2 (by norm_num)).div_const _)).add ((hTi 3 (by norm_num)).div_const _)
  have hIP : ∫ ξ, (f x + T 1 ξ + T 2 ξ / 2 + T 3 ξ / 6) ∂(stdPi ι) =
      f x + (∑ a, B (w a) (w a)) / 2 := by
    have i1 : Integrable (fun ξ => f x + T 1 ξ) (stdPi ι) :=
      (integrable_const _).add (hTi 1 (by norm_num))
    have i2 : Integrable (fun ξ => f x + T 1 ξ + T 2 ξ / 2) (stdPi ι) :=
      i1.add ((hTi 2 (by norm_num)).div_const _)
    rw [integral_add (f := fun ξ => f x + T 1 ξ + T 2 ξ / 2) (g := fun ξ => T 3 ξ / 6) i2
        ((hTi 3 (by norm_num)).div_const _),
      integral_add (f := fun ξ => f x + T 1 ξ) (g := fun ξ => T 2 ξ / 2) i1
        ((hTi 2 (by norm_num)).div_const _),
      integral_add (f := fun _ => f x) (g := fun ξ => T 1 ξ) (integrable_const _)
        (hTi 1 (by norm_num)),
      integral_div, integral_div, hodd 1 (by decide), hodd 3 (by decide), hI2]
    simp
  have key : ∫ ξ, f (x + Dl ξ) ∂(stdPi ι) - f x - (∑ a, B (w a) (w a)) / 2 =
      ∫ ξ, (f (x + Dl ξ) - (f x + T 1 ξ + T 2 ξ / 2 + T 3 ξ / 6)) ∂(stdPi ι) := by
    rw [integral_sub hfi hPi, hIP]; ring
  rw [key]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ξ, |f (x + Dl ξ) - (f x + T 1 ξ + T 2 ξ / 2 + T 3 ξ / 6)| ∂(stdPi ι)
      ≤ ∫ ξ, M * ‖Dl‖ ^ 4 * ‖ξ‖ ^ 4 ∂(stdPi ι) :=
        integral_mono (hfi.sub hPi).abs (norm4_integrable.const_mul _) hT
    _ = M * ‖Dl‖ ^ 4 * ∫ ξ, ‖ξ‖ ^ 4 ∂(stdPi ι) := integral_const_mul _ _
    _ ≤ M * ‖Dl‖ ^ 4 * (3 * (Fintype.card ι : ℝ) ^ 4) := by
        refine mul_le_mul_of_nonneg_left norm4_integral_le ?_
        exact mul_nonneg ((norm_nonneg _).trans (hM x)) (by positivity)

end Section811
end OrdinaryWildThreeHalves
