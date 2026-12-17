/-
  §8.12, the inner-level target `G`: the Gaussian max CDF written as a smoothed orthant integral
  `gaussianMaxCDF A s = E sOrth_λ(-BY)(s𝟙)` (when `AAᵀ = BBᵀ + λI`), hence `C²` in `s` with
  `|G''| ≤ (3k/√λ)²`; this is the regularity `shift_match` needs.
-/
import SelfNormalized.Section812Shift
import SelfNormalized.Section812Mixed

open Real MeasureTheory ProbabilityTheory Set Finset Complex
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {k : ℕ}

/-- `B y + √λ z`. -/
def pairMap (Bm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) (q : (Fin k → ℝ) × (Fin k → ℝ)) :
    Fin k → ℝ := fun j => Matrix.mulVec Bm q.1 j + √lam * q.2 j

theorem pairMap_measurable (Bm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) :
    Measurable (pairMap Bm lam) :=
  measurable_pi_lambda _ fun j =>
    (((measurable_pi_apply j).comp (mulVec_measurable Bm)).comp measurable_fst).add
      (((measurable_pi_apply j).comp measurable_snd).const_mul _)

/-- The law of `A g` is that of `B y + √λ z` when `AAᵀ = BBᵀ + λI`. -/
theorem mulVec_law (A Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    (hcov : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) :
    (stdPi (Fin k)).map (Matrix.mulVec A) =
      ((stdPi (Fin k)).prod (stdPi (Fin k))).map (pairMap Bm lam) := by
  haveI : IsProbabilityMeasure ((stdPi (Fin k)).map (Matrix.mulVec A)) :=
    isProbabilityMeasure_map (mulVec_measurable A).aemeasurable
  haveI : IsProbabilityMeasure (((stdPi (Fin k)).prod (stdPi (Fin k))).map (pairMap Bm lam)) :=
    isProbabilityMeasure_map (pairMap_measurable Bm lam).aemeasurable
  refine vec_ext _ _ fun r => ?_
  have hc : Continuous fun v : Fin k → ℝ => cexp ((∑ j, r j * v j : ℝ) * I) := by fun_prop
  rw [integral_map (mulVec_measurable A).aemeasurable hc.aestronglyMeasurable,
    integral_map (pairMap_measurable Bm lam).aemeasurable hc.aestronglyMeasurable]
  simp_rw [lin_mulVec]
  set cB : Fin k → ℝ := fun l => ∑ j, r j * Bm j l
  have rhs : ∀ q : (Fin k → ℝ) × (Fin k → ℝ),
      cexp ((∑ j, r j * pairMap Bm lam q j : ℝ) * I) =
      cexp ((∑ l, cB l * q.1 l : ℝ) * I) * cexp ((∑ j, (√lam * r j) * q.2 j : ℝ) * I) :=
    fun q => by
      have e : ∑ j, r j * pairMap Bm lam q j =
          ∑ l, cB l * q.1 l + ∑ j, (√lam * r j) * q.2 j := by
        simp only [pairMap, mul_add, Finset.sum_add_distrib]
        rw [lin_mulVec]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, ← Complex.exp_add]
      congr 1; push_cast; ring
  simp_rw [rhs]
  rw [integral_prod_mul (fun y : Fin k → ℝ => cexp ((∑ l, cB l * y l : ℝ) * I))
      (fun z : Fin k → ℝ => cexp ((∑ j, (√lam * r j) * z j : ℝ) * I)),
    pi_gauss_cf, pi_gauss_cf, pi_gauss_cf, ← Complex.exp_add]
  congr 1
  have hsq : ∑ j, (√lam * r j) ^ 2 = lam * ∑ j, r j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt hl]
  rw [hsq, hcov r]
  simp only [cB]
  push_cast; ring

/-- The all-ones vector. -/
def ones (k : ℕ) : Fin k → ℝ := fun _ => 1

theorem ones_norm : ‖ones k‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp [ones]

/-- **The Gaussian max CDF as a smoothed orthant integral.** -/
theorem gaussMax_smooth (A Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) (s : ℝ) :
    gaussianMaxCDF A s =
      ∫ y, sOrth lam (-(Matrix.mulVec Bm y)) (s • ones k) ∂(stdPi (Fin k)) := by
  have hcov' : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * (-A) j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2 := fun r => by
    rw [← hcov r]; refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_sq]
  have hS : MeasurableSet {v : Fin k → ℝ | ∀ j, -s ≤ v j} :=
    orthant_set_measurable id measurable_id _
  have e1 : {g : Fin k → ℝ | ∀ j, correlatedObservation A g j ≤ s} =
      Matrix.mulVec (-A) ⁻¹' {v | ∀ j, -s ≤ v j} := by
    ext g
    simp only [mem_setOf_eq, Set.mem_preimage, correlatedObservation, Matrix.neg_mulVec,
      Pi.neg_apply, neg_le_neg_iff, Matrix.mulVec, dotProduct]
  unfold gaussianMaxCDF
  rw [show standardArray k = stdPi (Fin k) from rfl, e1,
    ← map_measureReal_apply (mulVec_measurable (-A)) hS, mulVec_law (-A) Bm hl.le hcov',
    map_measureReal_apply (pairMap_measurable Bm lam) hS]
  have := prod_orthant_eq (stdPi (Fin k)) (fun y => Matrix.mulVec Bm y) (mulVec_measurable Bm) hl
    (fun _ => -s)
  refine this.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [sOrth, ones, Pi.smul_apply, smul_eq_mul, mul_one, Pi.neg_apply]
  refine Finset.prod_congr rfl fun j _ => congrArg Φc ?_
  ring

/-- Uniform bound on all derivatives of `sOrth` up to order 4. -/
theorem sOrth_dm {lam : ℝ} (hl : 0 < lam) (u v : Fin k → ℝ) (m : ℕ) (hm : m ≤ 4) :
    ‖iteratedFDeriv ℝ m (sOrth lam u) v‖ ≤ (3 * k / √lam) ^ m := by
  classical
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  rw [sOrth_eq hl u]
  refine (prod4_iter_bound Finset.univ _ _ m hm v).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ m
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

/-- The line function `s ↦ sOrth_λ(w)(s𝟙)` and its derivatives. -/
def lineF (lam : ℝ) (w : Fin k → ℝ) (s : ℝ) : ℝ := sOrth lam w (s • ones k)

theorem lineF_iter_abs {lam : ℝ} (hl : 0 < lam) (w : Fin k → ℝ) (m : ℕ) (hm : m ≤ 4) (s : ℝ) :
    |iteratedDeriv m (lineF lam w) s| ≤ (3 * k / √lam) ^ m := by
  have e : lineF lam w = fun t : ℝ => sOrth lam w (t • ones k) := rfl
  rw [e, ray_iteratedDeriv4 _ (sOrth_contDiff hl w) _ m hm s, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ m (sOrth lam w) (s • ones k)).le_opNorm _).trans ?_
  have hp : ∏ _i : Fin m, ‖ones k‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ones_norm
  calc _ ≤ (3 * k / √lam) ^ m * 1 :=
        mul_le_mul (sOrth_dm hl w _ m hm) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (by positivity)
    _ = _ := mul_one _

theorem lineF_hasDeriv {lam : ℝ} (hl : 0 < lam) (w : Fin k → ℝ) (m : ℕ) (hm : m < 3) (s : ℝ) :
    HasDerivAt (iteratedDeriv m (lineF lam w)) (iteratedDeriv (m + 1) (lineF lam w) s) s :=
  ray_hasDeriv _ ((sOrth_contDiff hl w).of_le (by exact_mod_cast (by norm_num : (3:ℕ) ≤ 4)))
    _ m hm s

/-- Lipschitz derivative of the line function. -/
theorem lineF_d1_lip {lam : ℝ} (hl : 0 < lam) (w : Fin k → ℝ) (x t : ℝ) :
    |iteratedDeriv 1 (lineF lam w) x - iteratedDeriv 1 (lineF lam w) t| ≤
      (3 * k / √lam) ^ 2 * |x - t| := by
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := iteratedDeriv 1 (lineF lam w)) (f' := iteratedDeriv 2 (lineF lam w))
    (fun y _ => (lineF_hasDeriv hl w 1 (by norm_num) y).hasDerivWithinAt)
    (fun y _ => by rw [Real.norm_eq_abs]; exact lineF_iter_abs hl w 2 (by norm_num) y)
    (mem_univ t) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

theorem lineF_param_continuous (lam : ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (Function.uncurry fun (y : Fin k → ℝ) (s : ℝ) =>
      lineF lam (-(Matrix.mulVec Bm y)) s) := by
  have hB : Continuous fun y : Fin k → ℝ => Matrix.mulVec Bm y :=
    (Matrix.mulVecLin Bm).continuous_of_finiteDimensional
  have hΦ : Continuous Φc := cdf_contDiff.continuous
  unfold Function.uncurry lineF sOrth
  refine continuous_finset_prod _ fun j _ => hΦ.comp ?_
  refine Continuous.div_const ?_ _
  refine Continuous.sub ?_ ?_
  · exact (continuous_apply j).comp (continuous_snd.smul continuous_const)
  · exact (continuous_apply j).comp ((continuous_neg.comp hB).comp continuous_fst)

/-- The Gaussian target as a function of the threshold. -/
def Gt (lam : ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : ℝ :=
  ∫ y, lineF lam (-(Matrix.mulVec Bm y)) s ∂(stdPi (Fin k))

/-- Its density. -/
def gt (lam : ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : ℝ :=
  ∫ y, deriv (lineF lam (-(Matrix.mulVec Bm y))) s ∂(stdPi (Fin k))

theorem deriv_param_meas (lam : ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    AEStronglyMeasurable (fun y => deriv (lineF lam (-(Matrix.mulVec Bm y))) s)
      (stdPi (Fin k)) := by
  have := measurable_deriv_with_param (lineF_param_continuous lam Bm)
  exact (this.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

theorem lineF_deriv_eq {lam : ℝ} (w : Fin k → ℝ) :
    deriv (lineF lam w) = iteratedDeriv 1 (lineF lam w) := iteratedDeriv_one.symm

theorem Gt_hasDeriv {lam : ℝ} (hl : 0 < lam) (Bm : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    HasDerivAt (Gt lam Bm) (gt lam Bm s) s := by
  have hF : ∀ x, AEStronglyMeasurable (fun y => lineF lam (-(Matrix.mulVec Bm y)) x)
      (stdPi (Fin k)) := fun x =>
    ((lineF_param_continuous lam Bm).comp (continuous_id.prodMk continuous_const)
      ).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdPi (Fin k))
    (F := fun x y => lineF lam (-(Matrix.mulVec Bm y)) x)
    (F' := fun x y => deriv (lineF lam (-(Matrix.mulVec Bm y))) x) (x₀ := s)
    (bound := fun _ => 3 * k / √lam) zero_lt_one (Filter.Eventually.of_forall hF)
    (Integrable.mono' (integrable_const (1 : ℝ)) (hF s)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact sOrth_abs lam _ _))
    (deriv_param_meas lam Bm s)
    (ae_of_all _ fun y x _ => by
      show ‖deriv (lineF lam (-(Matrix.mulVec Bm y))) x‖ ≤ 3 * k / √lam
      rw [Real.norm_eq_abs, lineF_deriv_eq]
      simpa using lineF_iter_abs hl (-(Matrix.mulVec Bm y)) 1 (by norm_num) x)
    (integrable_const _)
    (ae_of_all _ fun y x _ => by
      have := lineF_hasDeriv hl (-(Matrix.mulVec Bm y)) 0 (by norm_num) x
      rw [iteratedDeriv_zero, ← lineF_deriv_eq] at this
      exact this)
  exact this.2

theorem gt_lip {lam : ℝ} (hl : 0 < lam) (Bm : Matrix (Fin k) (Fin k) ℝ) (x t : ℝ) :
    |gt lam Bm x - gt lam Bm t| ≤ (3 * k / √lam) ^ 2 * |x - t| := by
  have hi : ∀ s, Integrable (fun y => deriv (lineF lam (-(Matrix.mulVec Bm y))) s)
      (stdPi (Fin k)) := fun s =>
    Integrable.mono' (integrable_const (3 * k / √lam)) (deriv_param_meas lam Bm s)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, lineF_deriv_eq]
        simpa using lineF_iter_abs hl (-(Matrix.mulVec Bm y)) 1 (by norm_num) s)
  unfold gt
  rw [← integral_sub (hi x) (hi t)]
  have := norm_integral_le_of_norm_le_const (μ := stdPi (Fin k))
    (C := (3 * k / √lam) ^ 2 * |x - t|)
    (f := fun y => deriv (lineF lam (-(Matrix.mulVec Bm y))) x -
      deriv (lineF lam (-(Matrix.mulVec Bm y))) t)
    (ae_of_all _ fun y => by
      show ‖deriv (lineF lam (-(Matrix.mulVec Bm y))) x -
        deriv (lineF lam (-(Matrix.mulVec Bm y))) t‖ ≤ _
      rw [Real.norm_eq_abs, lineF_deriv_eq]; exact lineF_d1_lip hl _ x t)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

theorem gaussMax_eq_Gt (A Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) :
    gaussianMaxCDF A = Gt lam Bm := funext fun s => gaussMax_smooth A Bm hl hcov s

/-- **Shift matching for the Gaussian target.** -/
theorem gauss_shift_match (A Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin k → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t C : ℝ} (hf : 0 < gt lam Bm t)
    (s : ℝ) :
    |gaussianMaxCDF A s + C - gaussianMaxCDF A (s + C / gt lam Bm t)| ≤
      (3 * k / √lam) ^ 2 * (|s - t| + |C| / gt lam Bm t) * (|C| / gt lam Bm t) := by
  rw [gaussMax_eq_Gt A Bm hl hcov]
  exact shift_match (by positivity) (Gt_hasDeriv hl Bm) (fun x => gt_lip hl Bm x t) hf s

end Section811
end OrdinaryWildThreeHalves
