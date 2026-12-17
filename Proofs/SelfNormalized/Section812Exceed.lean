/-
  §8.12, the base Gaussian exceedance in row form: the `J`-subvector of the correlated Gaussian
  `A g` has the law of `rowVec a b` when the covariances match (`subObs_law`); strict and non-strict
  exceedance coincide for nondegenerate coordinates (`exceed_eq_orthant`).
-/
import SelfNormalized.Section812Factor

open Real MeasureTheory ProbabilityTheory Set Finset Complex
open scoped NNReal
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {p k n : ℕ}

/-- The `e`-subvector of `A g`. -/
def subObs (A : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p) (g : Fin p → ℝ) : Fin k → ℝ :=
  fun l => ∑ m, A (e l) m * g m

theorem subObs_measurable (A : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p) :
    Measurable (subObs A e) :=
  measurable_pi_lambda _ fun l => Finset.measurable_sum _ fun m _ =>
    measurable_const.mul (measurable_pi_apply m)

/-- Law of a linear form in i.i.d. standard Gaussians. -/
theorem lin_law (c : Fin p → ℝ) :
    (stdPi (Fin p)).map (fun g => ∑ m, c m * g m) =
      gaussianReal 0 ⟨∑ m, c m ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  have hm : Measurable fun g : Fin p → ℝ => ∑ m, c m * g m :=
    Finset.measurable_sum _ fun m _ => measurable_const.mul (measurable_pi_apply m)
  haveI : IsProbabilityMeasure ((stdPi (Fin p)).map (fun g => ∑ m, c m * g m)) :=
    isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable]
  have e : ∀ g : Fin p → ℝ, cexp (t * (∑ m, c m * g m : ℝ) * I) =
      cexp ((∑ m, (t * c m) * g m : ℝ) * I) := fun g => by
    congr 1; push_cast; rw [Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [pi_gauss_cf]
  congr 1; push_cast
  simp only [mul_pow, ← Finset.mul_sum]
  ring

/-- **The subvector law in row form.** -/
theorem subObs_law (A : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p) (a b : Fin n → Fin k → ℝ)
    (hcov : ∀ r : Fin k → ℝ, ∑ m, (∑ l, r l * A (e l) m) ^ 2 =
      ∑ i, ((∑ j, r j * a i j) ^ 2 + (∑ j, r j * b i j) ^ 2)) :
    (stdPi (Fin p)).map (subObs A e) =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).map (rowVec a b) := by
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)) := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure ((stdPi (Fin p)).map (subObs A e)) :=
    isProbabilityMeasure_map (subObs_measurable A e).aemeasurable
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)).map (rowVec a b)) :=
    isProbabilityMeasure_map (rowVec_measurable a b).aemeasurable
  refine vec_ext _ _ fun r => ?_
  have hc : Continuous fun v : Fin k → ℝ => cexp ((∑ j, r j * v j : ℝ) * I) := by fun_prop
  rw [integral_map (subObs_measurable A e).aemeasurable hc.aestronglyMeasurable,
    integral_map (rowVec_measurable a b).aemeasurable hc.aestronglyMeasurable]
  have lhs : ∀ g : Fin p → ℝ, ∑ l, r l * subObs A e g l = ∑ m, (∑ l, r l * A (e l) m) * g m :=
    fun g => by
      simp only [subObs, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  have rhs : ∀ x : Fin n → ℝ × ℝ, ∑ j, r j * rowVec a b x j =
      ∑ i, ((∑ j, r j * a i j) * (x i).1 + (∑ j, r j * b i j) * (x i).2) := fun x => by
    simp only [rowVec, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j i => r j * (a i j * (x i).1)),
      Finset.sum_comm (f := fun j i => r j * (b i j * (x i).2))]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [lhs, rhs]
  rw [pi_gauss_cf, rows_gauss_cf, hcov r]

/-- **Strict = non-strict exceedance for a nondegenerate Gaussian subvector.** -/
theorem exceed_eq_orthant (A : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p)
    (a b : Fin n → Fin k → ℝ)
    (hcov : ∀ r : Fin k → ℝ, ∑ m, (∑ l, r l * A (e l) m) ^ 2 =
      ∑ i, ((∑ j, r j * a i j) ^ 2 + (∑ j, r j * b i j) ^ 2))
    (hdiag : ∀ l, ∑ m, A (e l) m ^ 2 ≠ 0) (s : ℝ) :
    (stdPi (Fin p)).real {g | ∀ l, s < subObs A e g l} =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {x | ∀ l, s ≤ rowVec a b x l} := by
  set γ := stdPi (Fin p)
  set V := subObs A e
  have hV := subObs_measurable A e
  have hS : MeasurableSet {v : Fin k → ℝ | ∀ l, s ≤ v l} := orthant_set_measurable id measurable_id _
  have e1 : {x : Fin n → ℝ × ℝ | ∀ l, s ≤ rowVec a b x l} = rowVec a b ⁻¹' {v | ∀ l, s ≤ v l} :=
    rfl
  rw [e1, ← map_measureReal_apply (rowVec_measurable a b) hS, ← subObs_law A e a b hcov,
    map_measureReal_apply hV hS]
  -- the atoms
  have hatom : ∀ l, γ {g | V g l = s} = 0 := fun l => by
    have hm : Measurable fun g => V g l := (measurable_pi_apply l).comp hV
    have hlaw := lin_law (fun m => A (e l) m)
    have hv : (⟨∑ m, A (e l) m ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
      intro h; exact hdiag l (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)
    have : γ.map (fun g => V g l) {s} = 0 := by
      rw [show (fun g => V g l) = fun g : Fin p → ℝ => ∑ m, A (e l) m * g m from rfl, hlaw]
      exact gaussianReal_absolutelyContinuous 0 hv (Real.volume_singleton)
    rwa [Measure.map_apply hm (measurableSet_singleton s)] at this
  have hsub : {g | ∀ l, s < V g l} ⊆ V ⁻¹' {v | ∀ l, s ≤ v l} := fun g hg l => (hg l).le
  have hdiff : V ⁻¹' {v | ∀ l, s ≤ v l} ⊆ {g | ∀ l, s < V g l} ∪ ⋃ l, {g | V g l = s} := by
    intro g hg
    by_cases h : ∀ l, s < V g l
    · exact Or.inl h
    · push_neg at h
      obtain ⟨l, hl⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨l, le_antisymm hl (hg l)⟩)
  have hnull : γ (⋃ l, {g | V g l = s}) = 0 := measure_iUnion_null hatom
  refine le_antisymm (measureReal_mono hsub) ?_
  calc γ.real (V ⁻¹' {v | ∀ l, s ≤ v l}) ≤ γ.real ({g | ∀ l, s < V g l} ∪ ⋃ l, {g | V g l = s}) :=
        measureReal_mono hdiff
    _ ≤ γ.real {g | ∀ l, s < V g l} + γ.real (⋃ l, {g | V g l = s}) := measureReal_union_le _ _
    _ = _ := by rw [measureReal_def (s := ⋃ l, {g | V g l = s}), hnull, ENNReal.toReal_zero, add_zero]

/-- Base rows realizing a factor `F` (needs `k ≤ n`). -/
theorem base_rows (hn : k ≤ n) (F : Matrix (Fin k) (Fin k) ℝ) :
    ∃ a₀ b₀ : Fin n → Fin k → ℝ, ∀ r : Fin k → ℝ,
      ∑ i, ((∑ j, r j * a₀ i j) ^ 2 + (∑ j, r j * b₀ i j) ^ 2) = ∑ l, (∑ j, r j * F j l) ^ 2 := by
  classical
  refine ⟨fun i j => if h : i.val < k then F j ⟨i.val, h⟩ else 0, fun _ _ => 0, fun r => ?_⟩
  simp only [mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have e : ∀ i : Fin n, (∑ j, r j * (if h : i.val < k then F j ⟨i.val, h⟩ else 0)) ^ 2 =
      if h : i.val < k then (∑ j, r j * F j ⟨i.val, h⟩) ^ 2 else 0 := fun i => by
    by_cases h : i.val < k
    · simp [h]
    · simp [h]
  simp_rw [e]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hn)) (Finset.subset_univ _)
    (fun i _ hi => by
      have : ¬ i.val < k := fun h => hi (Finset.mem_map.2 ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩)
      simp [this])]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Fin.castLEEmb, l.isLt]

/-- **Per-intersection weight against the base Gaussian exceedance.** With the base factor `B`
(`BBᵀ = M - (λ+τ₀)I`, `M = A_e A_eᵀ` the exceedance covariance, independent of the resample),
the lifted Edgeworth orthant mass with covariance `M + Δ` equals `P(A_e g > s𝟙) + ½ΣΔH̄ + edgeCorr`
up to `3k⁴(3k/√λ)⁴(τ₀² + (ck)²)`. -/
theorem base_weight (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (e : Fin k → Fin p)
    (hn : k ≤ n) (AL RL : Fin k → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (Bm Δ : Matrix (Fin k) (Fin k) ℝ) {lam τ₀ c : ℝ} (hl : 0 < lam) (hτ : 0 ≤ τ₀) (hc : 0 ≤ c)
    (hB : ∀ u : Fin k → ℝ, ∑ l, (∑ j, u j * Bm j l) ^ 2 =
      ∑ m, (∑ l, u l * A (e l) m) ^ 2 - (lam + τ₀) * ∑ j, u j ^ 2)
    (hΔ : ∀ j l, liftCov ν AL RL j l - ∑ m, A (e j) m * A (e l) m = Δ j l)
    (hΔs : ∀ j l, Δ j l = Δ l j)
    (hpert : ∀ u, 0 ≤ τ₀ * ∑ j, u j ^ 2 + quadM Δ u)
    (hcb : ∀ u, τ₀ * ∑ j, u j ^ 2 + quadM Δ u ≤ c * ∑ j, u j ^ 2)
    (hdiag : ∀ l, ∑ m, A (e l) m ^ 2 ≠ 0) (s : ℝ) :
    |(∫ x in gaussVec ν AL RL ⁻¹' orthant (fun _ => s), edgeρ ν x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) -
      (stdPi (Fin p)).real {g | ∀ l, s < subObs A e g l} -
      (∑ j, ∑ l, Δ j l * hessE lam (fun _ => s) Bm j l) / 2 -
      edgeCorr (fun i j => AL j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * RL j i)
          (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * RL j i) (edgeκ ν) (fun _ => s)| ≤
      (3 * k / √lam) ^ 4 * (τ₀ ^ 2 + (c * k) ^ 2) * (3 * (k : ℝ) ^ 4) := by
  classical
  -- perturbation factor
  obtain ⟨D₁, hD₁s, hD₁, hD₁q⟩ := psd_factor (fun j m => Δ j m + τ₀ * (if j = m then 1 else 0))
    (fun j m => by
      by_cases h : j = m
      · subst h; rfl
      · simp [h, Ne.symm h, hΔs j m])
    (fun u => by
      have := quadM_sub_smul Δ (-τ₀) u
      simp only [neg_mul, sub_neg_eq_add] at this
      rw [this]; linarith [hpert u])
  have hqD : ∀ u, quadM (fun j m => Δ j m + τ₀ * (if j = m then 1 else 0)) u =
      τ₀ * ∑ j, u j ^ 2 + quadM Δ u := fun u => by
    have := quadM_sub_smul Δ (-τ₀) u
    simp only [neg_mul, sub_neg_eq_add] at this
    rw [this]; ring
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
  have hD₀n : ‖matCLM D₀‖ ≤ √τ₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ => ?_
    rw [matCLM_apply]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have : Matrix.mulVec D₀ ξ j = √τ₀ * ξ j := by
      simp only [Matrix.mulVec, dotProduct, D₀, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ j) (Real.sqrt_nonneg _)
  have hD₁n : ‖matCLM D₁‖ ≤ √(c * k) :=
    matCLM_norm_le D₁ hc (fun ξ => by rw [hD₁q, hqD]; exact hcb ξ) hD₁s
  -- base factor and rows
  set M : Matrix (Fin k) (Fin k) ℝ := fun j m => ∑ q, A (e j) q * A (e m) q
  have hMq : ∀ u : Fin k → ℝ, quadM M u = ∑ q, (∑ l, u l * A (e l) q) ^ 2 := fun u => by
    have sw : ∀ f : Fin k → Fin k → Fin p → ℝ,
        ∑ q, ∑ j, ∑ m, f j m q = ∑ j, ∑ m, ∑ q, f j m q := fun f => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    simp only [quadM, M, sq_lin, Finset.mul_sum]
    rw [sw]
  obtain ⟨F, -, -, hF⟩ := psd_factor M (fun j m => Finset.sum_congr rfl fun q _ => by ring)
    (fun u => by rw [hMq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨a₀, b₀, hrows⟩ := base_rows hn F
  have hcov0 : ∀ r : Fin k → ℝ, ∑ q, (∑ l, r l * A (e l) q) ^ 2 =
      ∑ i, ((∑ j, r j * a₀ i j) ^ 2 + (∑ j, r j * b₀ i j) ^ 2) := fun r => by
    rw [hrows, hF, hMq]
  have h₀ : ∀ u : Fin k → ℝ, ∑ i, ((∑ j, u j * a₀ i j) ^ 2 + (∑ j, u j * b₀ i j) ^ 2) =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₀ j l) ^ 2 + lam * ∑ j, u j ^ 2 :=
    fun u => by rw [← hcov0, hB, hD₀q]; ring
  have h₁ : ∀ u : Fin k → ℝ, qf (liftCov ν AL RL) u =
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + ∑ l, (∑ j, u j * D₁ j l) ^ 2 + lam * ∑ j, u j ^ 2 :=
    fun u => by
      rw [hB, hD₁q, hqD, ← hMq]
      have : qf (liftCov ν AL RL) u = quadM M u + quadM Δ u := by
        simp only [qf, quadM, ← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← hΔ j l]; simp only [M]; ring
      rw [this]; ring
  have hΔ' : ∀ j l, ∑ a, D₁ j a * D₁ l a - ∑ a, D₀ j a * D₀ l a = Δ j l := fun j l => by
    rw [hD₁, hD₀]; ring
  have key := edge_weight_expand ν AL RL hσ a₀ b₀ Bm D₀ D₁ Δ hl h₀ h₁ hΔ' (fun _ => s)
  have hex := exceed_eq_orthant A e a₀ b₀ hcov0 hdiag s
  rw [hex]
  refine key.trans ?_
  have h4₀ : ‖matCLM D₀‖ ^ 4 ≤ τ₀ ^ 2 := by
    calc ‖matCLM D₀‖ ^ 4 ≤ √τ₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hD₀n 4
      _ = τ₀ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hτ]
  have h4₁ : ‖matCLM D₁‖ ^ 4 ≤ (c * k) ^ 2 := by
    calc ‖matCLM D₁‖ ^ 4 ≤ √(c * k) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hD₁n 4
      _ = (c * k) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  gcongr

end Section811
end OrdinaryWildThreeHalves
