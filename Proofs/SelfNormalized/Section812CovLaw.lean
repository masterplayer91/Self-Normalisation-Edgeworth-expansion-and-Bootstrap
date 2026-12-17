/-
  §8.12, the law of a row-form Gaussian vector as `B y + D ξ + √λ z` with `y, ξ, z` independent
  standard (`rowVec_law_decomp`), whenever the covariances match.
-/
import SelfNormalized.Section812CovExp

open Real MeasureTheory ProbabilityTheory Set Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- Two laws on `ℝ^k` with the same characteristic function coincide. -/
theorem vec_ext {k : ℕ} (μ₁ μ₂ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ r : Fin k → ℝ, ∫ v, cexp ((∑ j, r j * v j : ℝ) * I) ∂μ₁ =
      ∫ v, cexp ((∑ j, r j * v j : ℝ) * I) ∂μ₂) :
    μ₁ = μ₂ := by
  set e := (EuclideanSpace.measurableEquiv (Fin k)).symm
  have key : μ₁.map e = μ₂.map e := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have ht : t = e (e.symm t) := (e.apply_symm_apply t).symm
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin k) => cexp ((inner x t : ℝ) * I) := by
      fun_prop
    rw [charFun_apply, charFun_apply,
      integral_map e.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable hc.aestronglyMeasurable, ht]
    have hi : ∀ v r : Fin k → ℝ, (inner (e v) (e r) : ℝ) = ∑ j, r j * v j := fun v r => by
      simp [e, PiLp.inner_apply, EuclideanSpace.measurableEquiv]
    simp_rw [hi]
    exact h _
  rw [← e.map_symm_map (μ := μ₁), key, e.map_symm_map]

/-- The decomposed Gaussian `B y + D ξ + √λ z`. -/
def tripleMap {k : ℕ} (Bm Dm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ)
    (p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ)) : Fin k → ℝ :=
  fun j => Matrix.mulVec Bm p.1.1 j + Matrix.mulVec Dm p.1.2 j + √lam * p.2 j

theorem mulVec_measurable {k : ℕ} (Bm : Matrix (Fin k) (Fin k) ℝ) :
    Measurable fun y : Fin k → ℝ => Matrix.mulVec Bm y :=
  measurable_pi_lambda _ fun j => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => measurable_const.mul (measurable_pi_apply l)

theorem tripleMap_measurable {k : ℕ} (Bm Dm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) :
    Measurable (tripleMap Bm Dm lam) :=
  measurable_pi_lambda _ fun j =>
    ((((measurable_pi_apply j).comp (mulVec_measurable Bm)).comp
      (measurable_fst.comp measurable_fst)).add
      (((measurable_pi_apply j).comp (mulVec_measurable Dm)).comp
        (measurable_snd.comp measurable_fst))).add
      (((measurable_pi_apply j).comp measurable_snd).const_mul _)

theorem lin_mulVec {k : ℕ} (Bm : Matrix (Fin k) (Fin k) ℝ) (r y : Fin k → ℝ) :
    ∑ j, r j * Matrix.mulVec Bm y j = ∑ l, (∑ j, r j * Bm j l) * y l := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Row-form Gaussian as `B y + D ξ + √λ z`.** -/
theorem rowVec_law_decomp {n k : ℕ} (a b : Fin n → Fin k → ℝ)
    (Bm Dm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    (hcov : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * Dm j l) ^ 2 + lam * ∑ j, u j ^ 2) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).map (rowVec a b) =
      (((stdPi (Fin k)).prod (stdPi (Fin k))).prod (stdPi (Fin k))).map
        (tripleMap Bm Dm lam) := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (P₂.map (rowVec a b)) :=
    isProbabilityMeasure_map (rowVec_measurable a b).aemeasurable
  haveI : IsProbabilityMeasure ((((stdPi (Fin k)).prod (stdPi (Fin k))).prod
      (stdPi (Fin k))).map (tripleMap Bm Dm lam)) :=
    isProbabilityMeasure_map (tripleMap_measurable Bm Dm lam).aemeasurable
  refine vec_ext _ _ fun r => ?_
  have hc : Continuous fun v : Fin k → ℝ => cexp ((∑ j, r j * v j : ℝ) * I) := by fun_prop
  rw [integral_map (rowVec_measurable a b).aemeasurable hc.aestronglyMeasurable,
    integral_map (tripleMap_measurable Bm Dm lam).aemeasurable hc.aestronglyMeasurable]
  have lhs : ∀ x : Fin n → ℝ × ℝ, ∑ j, r j * rowVec a b x j =
      ∑ i, ((∑ j, r j * a i j) * (x i).1 + (∑ j, r j * b i j) * (x i).2) := fun x => by
    simp only [rowVec, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j i => r j * (a i j * (x i).1)),
      Finset.sum_comm (f := fun j i => r j * (b i j * (x i).2))]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [lhs]
  rw [rows_gauss_cf]
  set cB : Fin k → ℝ := fun l => ∑ j, r j * Bm j l
  set cD : Fin k → ℝ := fun l => ∑ j, r j * Dm j l
  have rhs : ∀ p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ),
      cexp ((∑ j, r j * tripleMap Bm Dm lam p j : ℝ) * I) =
      (cexp ((∑ l, cB l * p.1.1 l : ℝ) * I) * cexp ((∑ l, cD l * p.1.2 l : ℝ) * I)) *
        cexp ((∑ j, (√lam * r j) * p.2 j : ℝ) * I) := fun p => by
    have e : ∑ j, r j * tripleMap Bm Dm lam p j =
        ∑ l, cB l * p.1.1 l + ∑ l, cD l * p.1.2 l + ∑ j, (√lam * r j) * p.2 j := by
      simp only [tripleMap, mul_add, Finset.sum_add_distrib]
      rw [lin_mulVec, lin_mulVec]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [rhs]
  rw [integral_prod_mul (fun yξ : (Fin k → ℝ) × (Fin k → ℝ) =>
        cexp ((∑ l, cB l * yξ.1 l : ℝ) * I) * cexp ((∑ l, cD l * yξ.2 l : ℝ) * I))
      (fun z : Fin k → ℝ => cexp ((∑ j, (√lam * r j) * z j : ℝ) * I)),
    integral_prod_mul (fun y : Fin k → ℝ => cexp ((∑ l, cB l * y l : ℝ) * I))
      (fun ξ : Fin k → ℝ => cexp ((∑ l, cD l * ξ l : ℝ) * I)),
    pi_gauss_cf, pi_gauss_cf, pi_gauss_cf, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsq : ∑ j, (√lam * r j) ^ 2 = lam * ∑ j, r j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt hl]
  have := hcov r
  rw [hsq]
  simp only [cB, cD]
  rw [this]
  push_cast; ring

/-- The smoothed orthant `v ↦ ∏ⱼ Φ((vⱼ - uⱼ)/√λ) = P(v + √λ z ≥ u)`. -/
def sOrth {k : ℕ} (lam : ℝ) (u v : Fin k → ℝ) : ℝ := ∏ j, Φc ((v j - u j) / √lam)

/-- `sOrth` as a product of CDF factors of linear forms. -/
theorem sOrth_eq {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) :
    sOrth lam u = fun v => ∏ j, Φc (-u j / √lam +
      ((1 / √lam) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) v) := by
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  funext v
  refine Finset.prod_congr rfl fun j _ => congrArg Φc ?_
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  field_simp
  have := Real.mul_self_sqrt hl.le
  calc (v j - u j) * lam = (v j - u j) * (√lam * √lam) := by rw [this]
    _ = _ := by ring

theorem sOrth_contDiff {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) :
    ContDiff ℝ 4 (sOrth lam u) := by
  rw [sOrth_eq hl u]
  exact contDiff_prod fun j _ => factor_contDiff4 _ _

theorem sOrth_abs {k : ℕ} (lam : ℝ) (u v : Fin k → ℝ) : |sOrth lam u v| ≤ 1 :=
  abs_prod_cdf_le Finset.univ _

theorem sOrth_d4 {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u v : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ 4 (sOrth lam u) v‖ ≤ (3 * k / √lam) ^ 4 := by
  classical
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  rw [sOrth_eq hl u]
  refine (prod4_iter_bound Finset.univ _ _ 4 le_rfl v).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ 4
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

theorem sOrth_measurable {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) :
    Measurable (sOrth lam u) := (sOrth_contDiff hl u).continuous.measurable

/-- The orthant probability of a row-form Gaussian, smoothed out. -/
theorem rowVec_orthant_eq {n k : ℕ} (a b : Fin n → Fin k → ℝ)
    (Bm Dm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * Dm j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (u : Fin k → ℝ) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {x | ∀ j, u j ≤ rowVec a b x j} =
      ∫ y, ∫ ξ, sOrth lam u (Matrix.mulVec Bm y + Matrix.mulVec Dm ξ) ∂(stdPi (Fin k))
        ∂(stdPi (Fin k)) := by
  have hS : MeasurableSet {v : Fin k → ℝ | ∀ j, u j ≤ v j} :=
    orthant_set_measurable id measurable_id u
  have e1 : {x : Fin n → ℝ × ℝ | ∀ j, u j ≤ rowVec a b x j} =
      rowVec a b ⁻¹' {v | ∀ j, u j ≤ v j} := rfl
  rw [e1, ← map_measureReal_apply (rowVec_measurable a b) hS,
    rowVec_law_decomp a b Bm Dm hl.le hcov,
    map_measureReal_apply (tripleMap_measurable Bm Dm lam) hS]
  have hY : Measurable fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      fun j => Matrix.mulVec Bm q.1 j + Matrix.mulVec Dm q.2 j :=
    measurable_pi_lambda _ fun j =>
      (((measurable_pi_apply j).comp (mulVec_measurable Bm)).comp measurable_fst).add
        (((measurable_pi_apply j).comp (mulVec_measurable Dm)).comp measurable_snd)
  have := prod_orthant_eq ((stdPi (Fin k)).prod (stdPi (Fin k)))
    (fun q => fun j => Matrix.mulVec Bm q.1 j + Matrix.mulVec Dm q.2 j) hY hl u
  have e2 : tripleMap Bm Dm lam ⁻¹' {v | ∀ j, u j ≤ v j} =
      {p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) | ∀ j, u j ≤
        (Matrix.mulVec Bm p.1.1 j + Matrix.mulVec Dm p.1.2 j) + √lam * p.2 j} := rfl
  rw [e2, this]
  have hint : Integrable (fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      sOrth lam u (Matrix.mulVec Bm q.1 + Matrix.mulVec Dm q.2))
      ((stdPi (Fin k)).prod (stdPi (Fin k))) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun q => ?_)
    · exact ((sOrth_measurable hl u).comp (((mulVec_measurable Bm).comp measurable_fst).add
        ((mulVec_measurable Dm).comp measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact sOrth_abs lam u _
  rw [← integral_prod _ hint]
  rfl

/-- `D` as a continuous linear map. -/
def matCLM {k : ℕ} (Dm : Matrix (Fin k) (Fin k) ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin Dm)

theorem matCLM_apply {k : ℕ} (Dm : Matrix (Fin k) (Fin k) ℝ) (ξ : Fin k → ℝ) :
    matCLM Dm ξ = Matrix.mulVec Dm ξ := rfl

/-- Second-order term `Σₐ D²f(x)(D eₐ, D eₐ)` of the smoothed orthant. -/
def secondTerm {k : ℕ} (lam : ℝ) (u : Fin k → ℝ) (Dm : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin k → ℝ) : ℝ :=
  ∑ a, iteratedFDeriv ℝ 2 (sOrth lam u) x (fun _ => matCLM Dm (Pi.single a 1))

theorem secondTerm_continuous {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ)
    (Dm : Matrix (Fin k) (Fin k) ℝ) : Continuous (secondTerm lam u Dm) := by
  have hc := (sOrth_contDiff hl u).continuous_iteratedFDeriv (m := 2)
    (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))
  exact continuous_finset_sum _ fun a _ => (continuous_eval_const _).comp hc

theorem secondTerm_bound {k : ℕ} {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ)
    (Dm : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) :
    |secondTerm lam u Dm x| ≤ ∑ a : Fin k, (3 * k / √lam) ^ 2 * ‖matCLM Dm (Pi.single a 1)‖ ^ 2 := by
  classical
  unfold secondTerm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  have hD2 : ‖iteratedFDeriv ℝ 2 (sOrth lam u) x‖ ≤ (3 * k / √lam) ^ 2 := by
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
  have := multilin_bound (iteratedFDeriv ℝ 2 (sOrth lam u) x) (ContinuousLinearMap.id ℝ _)
    (matCLM Dm (Pi.single a 1))
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have hid : ‖ContinuousLinearMap.id ℝ (Fin k → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖iteratedFDeriv ℝ 2 (sOrth lam u) x‖ * ‖ContinuousLinearMap.id ℝ (Fin k → ℝ)‖ ^ 2 *
        ‖matCLM Dm (Pi.single a 1)‖ ^ 2
      ≤ (3 * k / √lam) ^ 2 * 1 ^ 2 * ‖matCLM Dm (Pi.single a 1)‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Covariance perturbation of Gaussian orthant probabilities.** Two row-form Gaussian vectors
with covariances `BBᵀ + D₀D₀ᵀ + λI` and `BBᵀ + D₁D₁ᵀ + λI`: their orthant probabilities differ by
the second-order term `½ E[Σₐ D²s(By)(D₁eₐ, D₁eₐ) - D²s(By)(D₀eₐ, D₀eₐ)]` of the smoothed orthant
`s`, up to `3k⁴ (3k/√λ)⁴ (‖D₀‖⁴ + ‖D₁‖⁴)`. -/
theorem cov_perturb {n k : ℕ} (a₀ b₀ a₁ b₁ : Fin n → Fin k → ℝ)
    (Bm D₀ D₁ : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 < lam)
    (h₀ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₀ i j) ^ 2 + (∑ j, u j * b₀ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₀ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (h₁ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₁ i j) ^ 2 + (∑ j, u j * b₁ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2)
    (u : Fin k → ℝ) :
    |(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, u j ≤ rowVec a₁ b₁ x j} -
        (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, u j ≤ rowVec a₀ b₀ x j} -
        (∫ y, (secondTerm lam u D₁ (Matrix.mulVec Bm y) -
          secondTerm lam u D₀ (Matrix.mulVec Bm y)) ∂(stdPi (Fin k))) / 2| ≤
      (3 * k / √lam) ^ 4 * (‖matCLM D₀‖ ^ 4 + ‖matCLM D₁‖ ^ 4) * (3 * (k : ℝ) ^ 4) := by
  classical
  set f := sOrth lam u
  set M := (3 * k / √lam) ^ 4
  have hf := sOrth_contDiff hl u
  have hM : ∀ v, ‖iteratedFDeriv ℝ 4 f v‖ ≤ M := sOrth_d4 hl u
  set I : Matrix (Fin k) (Fin k) ℝ → (Fin k → ℝ) → ℝ := fun Dm y =>
    ∫ ξ, f (Matrix.mulVec Bm y + Matrix.mulVec Dm ξ) ∂(stdPi (Fin k))
  have hexp : ∀ (Dm : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ),
      |I Dm y - f (Matrix.mulVec Bm y) - secondTerm lam u Dm (Matrix.mulVec Bm y) / 2| ≤
        M * ‖matCLM Dm‖ ^ 4 * (3 * (k : ℝ) ^ 4) := fun Dm y => by
    have := gauss_expand f hf (fun v => sOrth_abs lam u v) hM (Matrix.mulVec Bm y) (matCLM Dm)
    simp only [Fintype.card_fin, matCLM_apply] at this
    convert this using 3
    simp only [secondTerm, iteratedFDeriv_two_apply, matCLM_apply]
    rfl
  -- integrability
  have hjoint : ∀ Dm : Matrix (Fin k) (Fin k) ℝ, Integrable (fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      f (Matrix.mulVec Bm q.1 + Matrix.mulVec Dm q.2)) ((stdPi (Fin k)).prod (stdPi (Fin k))) :=
    fun Dm => by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun q => ?_)
      · exact ((sOrth_measurable hl u).comp (((mulVec_measurable Bm).comp measurable_fst).add
          ((mulVec_measurable Dm).comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact sOrth_abs lam u _
  have hIi : ∀ Dm, Integrable (I Dm) (stdPi (Fin k)) := fun Dm => (hjoint Dm).integral_prod_left
  have hSi : ∀ Dm : Matrix (Fin k) (Fin k) ℝ,
      Integrable (fun y => secondTerm lam u Dm (Matrix.mulVec Bm y)) (stdPi (Fin k)) := fun Dm =>
    Integrable.mono' (integrable_const _)
      ((secondTerm_continuous hl u Dm).comp (Matrix.mulVecLin Bm).continuous_of_finiteDimensional
        |>.aestronglyMeasurable) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs]; exact secondTerm_bound hl u Dm _)
  rw [rowVec_orthant_eq a₁ b₁ Bm D₁ hl h₁ u, rowVec_orthant_eq a₀ b₀ Bm D₀ hl h₀ u]
  have key : (∫ y, I D₁ y ∂(stdPi (Fin k))) - (∫ y, I D₀ y ∂(stdPi (Fin k))) -
      (∫ y, (secondTerm lam u D₁ (Matrix.mulVec Bm y) -
        secondTerm lam u D₀ (Matrix.mulVec Bm y)) ∂(stdPi (Fin k))) / 2 =
      ∫ y, ((I D₁ y - f (Matrix.mulVec Bm y) - secondTerm lam u D₁ (Matrix.mulVec Bm y) / 2) -
        (I D₀ y - f (Matrix.mulVec Bm y) - secondTerm lam u D₀ (Matrix.mulVec Bm y) / 2))
        ∂(stdPi (Fin k)) := by
    have e : (fun y => (I D₁ y - f (Matrix.mulVec Bm y) -
        secondTerm lam u D₁ (Matrix.mulVec Bm y) / 2) -
        (I D₀ y - f (Matrix.mulVec Bm y) - secondTerm lam u D₀ (Matrix.mulVec Bm y) / 2)) =
        fun y => (I D₁ y - I D₀ y) - (secondTerm lam u D₁ (Matrix.mulVec Bm y) -
          secondTerm lam u D₀ (Matrix.mulVec Bm y)) / 2 := funext fun y => by ring
    rw [e, integral_sub (f := fun y => I D₁ y - I D₀ y)
        (g := fun y => (secondTerm lam u D₁ (Matrix.mulVec Bm y) -
          secondTerm lam u D₀ (Matrix.mulVec Bm y)) / 2)
        ((hIi D₁).sub (hIi D₀)) (((hSi D₁).sub (hSi D₀)).div_const 2),
      integral_sub (f := I D₁) (g := I D₀) (hIi D₁) (hIi D₀), integral_div]
  show |(∫ y, I D₁ y ∂(stdPi (Fin k))) - (∫ y, I D₀ y ∂(stdPi (Fin k))) - _| ≤ _
  rw [key]
  have hb : ∀ y, |(I D₁ y - f (Matrix.mulVec Bm y) - secondTerm lam u D₁ (Matrix.mulVec Bm y) / 2) -
      (I D₀ y - f (Matrix.mulVec Bm y) - secondTerm lam u D₀ (Matrix.mulVec Bm y) / 2)| ≤
      M * (‖matCLM D₀‖ ^ 4 + ‖matCLM D₁‖ ^ 4) * (3 * (k : ℝ) ^ 4) := fun y => by
    refine (abs_sub _ _).trans ?_
    have := hexp D₁ y; have := hexp D₀ y
    nlinarith
  have := norm_integral_le_of_norm_le_const (μ := stdPi (Fin k))
    (C := M * (‖matCLM D₀‖ ^ 4 + ‖matCLM D₁‖ ^ 4) * (3 * (k : ℝ) ^ 4))
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

end Section811
end OrdinaryWildThreeHalves
