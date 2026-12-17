/-
  §8.12, characteristic functions of linear forms in standard Gaussians, and the joint law
  of one row and the Gaussian vector (row `i` plus an independent `B y + √λ z` remainder).
-/
import SelfNormalized.Section812Mixed

open Real MeasureTheory ProbabilityTheory Set Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem std_cf (c : ℝ) :
    ∫ x, cexp ((c * x : ℝ) * I) ∂(gaussianReal 0 1) = cexp (-((c ^ 2 : ℝ) : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at h
  push_cast at h ⊢
  rw [h]; congr 1; ring

/-- CF of a linear form in i.i.d. standard Gaussians. -/
theorem pi_gauss_cf {m : Type*} [Fintype m] (c : m → ℝ) :
    ∫ ξ, cexp ((∑ l, c l * ξ l : ℝ) * I) ∂(Measure.pi fun _ : m => gaussianReal 0 1) =
      cexp (-((∑ l, c l ^ 2 : ℝ) : ℂ) / 2) := by
  have e : ∀ ξ : m → ℝ, cexp ((∑ l, c l * ξ l : ℝ) * I) = ∏ l, cexp ((c l * ξ l : ℝ) * I) :=
    fun ξ => by rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  simp_rw [e]
  have hprod : ∫ ξ : m → ℝ, ∏ l, cexp ((c l * ξ l : ℝ) * I)
      ∂(Measure.pi fun _ : m => gaussianReal 0 1) =
      ∏ l, ∫ x, cexp ((c l * x : ℝ) * I) ∂(gaussianReal 0 1) := by
    let ms : ∀ _ : m, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
    exact @integral_fintype_prod_eq_prod ℂ _ m _ (fun _ => ℝ)
      (fun l x => cexp ((c l * x : ℝ) * I)) ms
      (fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1)))
  rw [hprod]
  simp_rw [std_cf]
  rw [← Complex.exp_sum]; congr 1; push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; congr 1; funext l; ring

theorem plane_cf (a b : ℝ) :
    ∫ q : ℝ × ℝ, cexp ((a * q.1 + b * q.2 : ℝ) * I) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      cexp (-((a ^ 2 + b ^ 2 : ℝ) : ℂ) / 2) := by
  have e : ∀ q : ℝ × ℝ, cexp ((a * q.1 + b * q.2 : ℝ) * I) =
      cexp ((a * q.1 : ℝ) * I) * cexp ((b * q.2 : ℝ) * I) := fun q => by
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_prod_mul (fun x => cexp ((a * x : ℝ) * I)) (fun y => cexp ((b * y : ℝ) * I)),
    std_cf, std_cf, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- CF of a linear form in i.i.d. standard Gaussian rows `(Gᵢ, Zᵢ)`. -/
theorem rows_gauss_cf {n : ℕ} (a b : Fin n → ℝ) :
    ∫ x, cexp ((∑ i, (a i * (x i).1 + b i * (x i).2) : ℝ) * I)
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      cexp (-((∑ i, (a i ^ 2 + b i ^ 2) : ℝ) : ℂ) / 2) := by
  have e : ∀ x : Fin n → ℝ × ℝ, cexp ((∑ i, (a i * (x i).1 + b i * (x i).2) : ℝ) * I) =
      ∏ i, cexp ((a i * (x i).1 + b i * (x i).2 : ℝ) * I) :=
    fun x => by rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  simp_rw [e]
  have hprod : ∫ x : Fin n → ℝ × ℝ, ∏ i, cexp ((a i * (x i).1 + b i * (x i).2 : ℝ) * I)
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∏ i, ∫ q : ℝ × ℝ, cexp ((a i * q.1 + b i * q.2 : ℝ) * I)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    let ms : ∀ _ : Fin n, MeasureSpace (ℝ × ℝ) :=
      fun _ => ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ × ℝ)
      (fun i q => cexp ((a i * q.1 + b i * q.2 : ℝ) * I)) ms
      (fun _ => inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1))))
  rw [hprod]
  simp_rw [plane_cf]
  rw [← Complex.exp_sum]; congr 1; push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; congr 1; funext l; ring

/-- `(ℝ × ℝ) × ℝ^k ≃ᵐ EuclideanSpace ℝ (Fin 2 ⊕ Fin k)`. -/
def jointEquiv (k : ℕ) : (ℝ × ℝ) × (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2 ⊕ Fin k) :=
  ((MeasurableEquiv.finTwoArrow.symm).prodCongr (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin k => ℝ)).symm.trans
      (EuclideanSpace.measurableEquiv _).symm)

theorem jointEquiv_inner {k : ℕ} (p r : (ℝ × ℝ) × (Fin k → ℝ)) :
    inner (jointEquiv k p) (jointEquiv k r) =
      r.1.1 * p.1.1 + r.1.2 * p.1.2 + ∑ j, r.2 j * p.2 j := by
  simp [jointEquiv, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, EuclideanSpace.measurableEquiv]
  rfl

/-- Two laws on `(ℝ × ℝ) × ℝ^k` with the same characteristic function coincide. -/
theorem joint_ext {k : ℕ} (μ₁ μ₂ : Measure ((ℝ × ℝ) × (Fin k → ℝ))) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h : ∀ r : (ℝ × ℝ) × (Fin k → ℝ),
      ∫ p, cexp ((r.1.1 * p.1.1 + r.1.2 * p.1.2 + ∑ j, r.2 j * p.2 j : ℝ) * I) ∂μ₁ =
        ∫ p, cexp ((r.1.1 * p.1.1 + r.1.2 * p.1.2 + ∑ j, r.2 j * p.2 j : ℝ) * I) ∂μ₂) :
    μ₁ = μ₂ := by
  set e := jointEquiv k
  have key : μ₁.map e = μ₂.map e := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have ht : t = e (e.symm t) := (e.apply_symm_apply t).symm
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin k) =>
        cexp ((inner x t : ℝ) * I) := by fun_prop
    rw [charFun_apply, charFun_apply,
      integral_map e.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable hc.aestronglyMeasurable, ht]
    have := h (e.symm t)
    convert this using 3 <;> rw [jointEquiv_inner]
  rw [← e.map_symm_map (μ := μ₁), key, e.map_symm_map]

/-- Gaussian vector with row coefficient vectors `a i, b i ∈ ℝ^k`. -/
def rowVec {n k : ℕ} (a b : Fin n → Fin k → ℝ) (x : Fin n → ℝ × ℝ) : Fin k → ℝ :=
  fun j => ∑ i, (a i j * (x i).1 + b i j * (x i).2)

theorem rowVec_measurable {n k : ℕ} (a b : Fin n → Fin k → ℝ) : Measurable (rowVec a b) := by
  refine measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun x : Fin n → ℝ × ℝ => (x i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable fun x : Fin n → ℝ × ℝ => (x i).2 :=
    measurable_snd.comp (measurable_pi_apply i)
  exact (h1.const_mul _).add (h2.const_mul _)

/-- The decomposed side: `(q, B y + α q₁ + β q₂ + √λ z)`. -/
def decompMap {k : ℕ} (Bm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) (α β : Fin k → ℝ)
    (p : (ℝ × ℝ) × ((Fin k → ℝ) × (Fin k → ℝ))) : (ℝ × ℝ) × (Fin k → ℝ) :=
  (p.1, fun j => (Matrix.mulVec Bm p.2.1) j + (α j * p.1.1 + β j * p.1.2) + √lam * p.2.2 j)

theorem decompMap_measurable {k : ℕ} (Bm : Matrix (Fin k) (Fin k) ℝ) (lam : ℝ) (α β : Fin k → ℝ) :
    Measurable (decompMap Bm lam α β) := by
  refine measurable_fst.prodMk (measurable_pi_lambda _ fun j => ?_)
  have hB : Measurable fun p : (ℝ × ℝ) × ((Fin k → ℝ) × (Fin k → ℝ)) => (Matrix.mulVec Bm p.2.1) j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ => measurable_const.mul
      ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))
  exact (hB.add (((measurable_fst.comp measurable_fst).const_mul _).add
    ((measurable_snd.comp measurable_fst).const_mul _))).add
    (((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).const_mul _)

/-- **Joint law of a row and the Gaussian vector.** If the covariance of the other rows
dominates `λ I` with square-root factor `B` (`hB`), then `(xᵢ₀, V x)` has the law of
`(q, B y + α q₁ + β q₂ + √λ z)` with `q, y, z` independent standard. -/
theorem row_joint_law {n k : ℕ} (a b : Fin n → Fin k → ℝ) (i₀ : Fin n)
    (Bm : Matrix (Fin k) (Fin k) ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    (hB : ∀ u : Fin k → ℝ, ∑ l, (∑ j, u j * Bm j l) ^ 2 + lam * ∑ j, u j ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2)) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun x => (x i₀, rowVec a b x)) =
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((Measure.pi fun _ : Fin k => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin k => gaussianReal 0 1))).map
        (decompMap Bm lam (a i₀) (b i₀)) := by
  classical
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  set γk := Measure.pi fun _ : Fin k => gaussianReal 0 1
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure γk := Measure.pi.instIsProbabilityMeasure _
  have hm1 : Measurable fun x : Fin n → ℝ × ℝ => (x i₀, rowVec a b x) :=
    (measurable_pi_apply i₀).prodMk (rowVec_measurable a b)
  haveI : IsProbabilityMeasure (P₂.map fun x => (x i₀, rowVec a b x)) :=
    isProbabilityMeasure_map hm1.aemeasurable
  haveI : IsProbabilityMeasure ((((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
      (γk.prod γk)).map (decompMap Bm lam (a i₀) (b i₀))) :=
    isProbabilityMeasure_map (decompMap_measurable Bm lam _ _).aemeasurable
  refine joint_ext _ _ fun r => ?_
  have hc : Continuous fun p : (ℝ × ℝ) × (Fin k → ℝ) =>
      cexp ((r.1.1 * p.1.1 + r.1.2 * p.1.2 + ∑ j, r.2 j * p.2 j : ℝ) * I) := by fun_prop
  rw [integral_map hm1.aemeasurable hc.aestronglyMeasurable,
    integral_map (decompMap_measurable Bm lam _ _).aemeasurable hc.aestronglyMeasurable]
  -- coefficients
  set A : Fin n → ℝ := fun i => (if i = i₀ then r.1.1 else 0) + ∑ j, r.2 j * a i j
  set Bc : Fin n → ℝ := fun i => (if i = i₀ then r.1.2 else 0) + ∑ j, r.2 j * b i j
  have swap : ∀ (f : Fin n → Fin k → ℝ) (g : Fin n → ℝ),
      ∑ j, r.2 j * ∑ i, f i j * g i = ∑ i, (∑ j, r.2 j * f i j) * g i := fun f g => by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have lhs : ∀ x : Fin n → ℝ × ℝ, r.1.1 * (x i₀).1 + r.1.2 * (x i₀).2 +
      ∑ j, r.2 j * rowVec a b x j = ∑ i, (A i * (x i).1 + Bc i * (x i).2) := fun x => by
    have e1 : ∑ j, r.2 j * rowVec a b x j = ∑ j, r.2 j * ∑ i, a i j * (x i).1 +
        ∑ j, r.2 j * ∑ i, b i j * (x i).2 := by
      simp only [rowVec, Finset.sum_add_distrib, mul_add]
    rw [e1, swap a (fun i => (x i).1), swap b (fun i => (x i).2)]
    simp only [A, Bc, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  simp_rw [lhs]
  rw [rows_gauss_cf]
  -- right side
  set c : Fin k → ℝ := fun l => ∑ j, r.2 j * Bm j l
  set a0 := r.1.1 + ∑ j, r.2 j * a i₀ j
  set b0 := r.1.2 + ∑ j, r.2 j * b i₀ j
  have rhs : ∀ p : (ℝ × ℝ) × ((Fin k → ℝ) × (Fin k → ℝ)),
      cexp ((r.1.1 * (decompMap Bm lam (a i₀) (b i₀) p).1.1 +
        r.1.2 * (decompMap Bm lam (a i₀) (b i₀) p).1.2 +
        ∑ j, r.2 j * (decompMap Bm lam (a i₀) (b i₀) p).2 j : ℝ) * I) =
      cexp ((a0 * p.1.1 + b0 * p.1.2 : ℝ) * I) *
        (cexp ((∑ l, c l * p.2.1 l : ℝ) * I) *
          cexp ((∑ j, (√lam * r.2 j) * p.2.2 j : ℝ) * I)) := fun p => by
    have hr : r.1.1 * (decompMap Bm lam (a i₀) (b i₀) p).1.1 +
        r.1.2 * (decompMap Bm lam (a i₀) (b i₀) p).1.2 +
        ∑ j, r.2 j * (decompMap Bm lam (a i₀) (b i₀) p).2 j =
        (a0 * p.1.1 + b0 * p.1.2) + ∑ l, c l * p.2.1 l + ∑ j, (√lam * r.2 j) * p.2.2 j := by
      have hBy : ∑ j, r.2 j * (Matrix.mulVec Bm p.2.1) j = ∑ l, c l * p.2.1 l := by
        simp only [Matrix.mulVec, dotProduct, c]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      simp only [decompMap, mul_add, Finset.sum_add_distrib]
      rw [hBy]
      simp only [a0, b0, add_mul, Finset.sum_mul]
      simp only [← Finset.sum_mul]
      ring_nf
      simp only [Finset.mul_sum]
      ring_nf
    rw [hr, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [rhs]
  rw [integral_prod_mul (fun q : ℝ × ℝ => cexp ((a0 * q.1 + b0 * q.2 : ℝ) * I))
      (fun yz : (Fin k → ℝ) × (Fin k → ℝ) => cexp ((∑ l, c l * yz.1 l : ℝ) * I) *
        cexp ((∑ j, (√lam * r.2 j) * yz.2 j : ℝ) * I)),
    integral_prod_mul (fun y : Fin k → ℝ => cexp ((∑ l, c l * y l : ℝ) * I))
      (fun z : Fin k → ℝ => cexp ((∑ j, (√lam * r.2 j) * z j : ℝ) * I)),
    plane_cf, pi_gauss_cf, pi_gauss_cf, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  -- exponents
  have hsplit : ∑ i, (A i ^ 2 + Bc i ^ 2) = (a0 ^ 2 + b0 ^ 2) +
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, r.2 j * a i j) ^ 2 + (∑ j, r.2 j * b i j) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [A, Bc, a0, b0]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [A, Bc, this]
  have hBr := hB r.2
  have hsq : ∑ j, (√lam * r.2 j) ^ 2 = lam * ∑ j, r.2 j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt hl]
  rw [hsplit, ← hBr, hsq]
  simp only [c]
  push_cast; ring

/-- Quadratic form `uᵀ M u`. -/
def quadM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : ℝ :=
  ∑ j, ∑ m, u j * u m * M j m

theorem sq_lin {k : ℕ} (u v : Fin k → ℝ) :
    (∑ j, u j * v j) ^ 2 = ∑ j, ∑ m, u j * u m * (v j * v m) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring

/-- **Square-root factor of the remainder covariance.** If the other rows' covariance dominates
`λ I`, there is a matrix `B` with `Σ_l (Σ_j u_j B_{jl})² + λ|u|² = Σ_{i ≠ i₀} (u·aᵢ)² + (u·bᵢ)²`. -/
theorem exists_decomp {n k : ℕ} (a b : Fin n → Fin k → ℝ) (i₀ : Fin n) (lam : ℝ)
    (hlo : ∀ u : Fin k → ℝ, lam * ∑ j, u j ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2)) :
    ∃ Bm : Matrix (Fin k) (Fin k) ℝ, ∀ u : Fin k → ℝ,
      ∑ l, (∑ j, u j * Bm j l) ^ 2 + lam * ∑ j, u j ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) := by
  classical
  set S : Matrix (Fin k) (Fin k) ℝ := fun j m =>
    ∑ i ∈ Finset.univ.erase i₀, (a i j * a i m + b i j * b i m) - lam * (if j = m then 1 else 0)
  have hq : ∀ u, quadM S u = ∑ i ∈ Finset.univ.erase i₀,
      ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) - lam * ∑ j, u j ^ 2 := fun u => by
    simp only [quadM, S, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sq_lin]
    congr 1
    · have swap3 : ∀ f : Fin k → Fin k → Fin n → ℝ,
          ∑ j, ∑ m, ∑ i ∈ Finset.univ.erase i₀, f j m i =
            ∑ i ∈ Finset.univ.erase i₀, ∑ j, ∑ m, f j m i := fun f => by
        calc ∑ j, ∑ m, ∑ i ∈ Finset.univ.erase i₀, f j m i
            = ∑ j, ∑ i ∈ Finset.univ.erase i₀, ∑ m, f j m i :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      simp only [Finset.sum_add_distrib, mul_add]
      congr 1 <;> exact swap3 _
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hS : S.PosSemidef := by
    refine ⟨?_, fun x => ?_⟩
    · ext j m
      simp only [Matrix.conjTranspose_apply, star_trivial, S]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · by_cases h : j = m
        · subst h; rfl
        · simp [h, Ne.symm h]
    · have := hq x
      have h0 := hlo x
      have e : dotProduct (star x) (S.mulVec x) = quadM S x := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, quadM, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      rw [e, this]; linarith
  refine ⟨hS.sqrt, fun u => ?_⟩
  have hsym : ∀ j l, hS.sqrt j l = hS.sqrt l j := fun j l => by
    have := hS.posSemidef_sqrt.1.apply l j
    simpa using this
  have hmul := hS.sqrt_mul_self
  have key : ∑ l, (∑ j, u j * hS.sqrt j l) ^ 2 = quadM S u := by
    simp only [sq_lin, quadM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hSjm : S j m = ∑ l, hS.sqrt j l * hS.sqrt l m := by
      rw [← Matrix.mul_apply, hmul]
    rw [hSjm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsym l m]
  rw [key, hq]; ring

/-- **Row Lipschitz bound under the product Gaussian law.** For row `i₀` with Hermite weight
`He_a(Gᵢ₀) He_b(Zᵢ₀)` (`a + b = 3`), if the other rows' covariance dominates `λ I`, lowering the
orthant thresholds by `δ` changes `E[weight · 1{V ∈ orthant}]` by at most
`k · 3(δ/√λ) · (Σⱼ (|aᵢ₀ⱼ/√λ| + |bᵢ₀ⱼ/√λ|))³ · E[|He_a He_b| (|G| + |Z|)³]`. -/
theorem rowVec_lip {n k : ℕ} (a b : Fin n → Fin k → ℝ) (i₀ : Fin n) {lam : ℝ} (hl : 0 < lam)
    (hlo : ∀ u : Fin k → ℝ, lam * ∑ j, u j ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2))
    (t : Fin k → ℝ) (ea eb : ℕ) (hab : ea + eb = 3) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ x, he ea (x i₀).1 * he eb (x i₀).2 *
        ({v : Fin k → ℝ | ∀ j, t j - δ ≤ v j}.indicator 1 (rowVec a b x) -
          {v : Fin k → ℝ | ∀ j, t j ≤ v j}.indicator 1 (rowVec a b x))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      k * (3 * (δ / √lam)) * (∑ j, (|a i₀ j / √lam| + |b i₀ j / √lam|)) ^ 3 *
        ∫ q : ℝ × ℝ, |he ea q.1 * he eb q.2| * (|q.1| + |q.2|) ^ 3
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨Bm, hB⟩ := exists_decomp a b i₀ lam hlo
  have hlaw := row_joint_law a b i₀ Bm hl.le hB
  set γγ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set γk := Measure.pi fun _ : Fin k => gaussianReal 0 1
  haveI : IsProbabilityMeasure γk := Measure.pi.instIsProbabilityMeasure _
  set S₁ := {v : Fin k → ℝ | ∀ j, t j - δ ≤ v j}
  set S₂ := {v : Fin k → ℝ | ∀ j, t j ≤ v j}
  have hS₁ : MeasurableSet S₁ := orthant_set_measurable id measurable_id _
  have hS₂ : MeasurableSet S₂ := orthant_set_measurable id measurable_id _
  set Q : ℝ × ℝ → ℝ := fun q => he ea q.1 * he eb q.2
  have hQm : Measurable Q := ((he_measurable ea).comp measurable_fst).mul
    ((he_measurable eb).comp measurable_snd)
  set F : (ℝ × ℝ) × (Fin k → ℝ) → ℝ := fun p => Q p.1 * (S₁.indicator 1 p.2 - S₂.indicator 1 p.2)
  have hFm : Measurable F := (hQm.comp measurable_fst).mul
    (((measurable_const.indicator hS₁).comp measurable_snd).sub
      ((measurable_const.indicator hS₂).comp measurable_snd))
  have hm1 : Measurable fun x : Fin n → ℝ × ℝ => (x i₀, rowVec a b x) :=
    (measurable_pi_apply i₀).prodMk (rowVec_measurable a b)
  have step1 : ∫ x, he ea (x i₀).1 * he eb (x i₀).2 * (S₁.indicator 1 (rowVec a b x) -
      S₂.indicator 1 (rowVec a b x)) ∂(Measure.pi fun _ : Fin n => γγ) =
      ∫ p, F (decompMap Bm lam (a i₀) (b i₀) p) ∂(γγ.prod (γk.prod γk)) := by
    have e1 := integral_map hm1.aemeasurable hFm.aestronglyMeasurable
      (μ := Measure.pi fun _ : Fin n => γγ)
    have e2 := integral_map (decompMap_measurable Bm lam (a i₀) (b i₀)).aemeasurable
      hFm.aestronglyMeasurable (μ := γγ.prod (γk.prod γk))
    rw [hlaw] at e1
    rw [← e2, e1]
  have hMv : Measurable fun y : Fin k → ℝ => Matrix.mulVec Bm y :=
    measurable_pi_lambda _ fun j => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun l _ => measurable_const.mul (measurable_pi_apply l)
  -- Fubini
  set W : (ℝ × ℝ) → ((Fin k → ℝ) × (Fin k → ℝ)) → Fin k → ℝ := fun q yz =>
    fun j => (Matrix.mulVec Bm yz.1) j + (a i₀ j * q.1 + b i₀ j * q.2) + √lam * yz.2 j
  have hQi : Integrable Q γγ :=
    (he_mono_integrable ea eb 0 0).congr (ae_of_all _ fun q => by simp [Q])
  have hint : Integrable (fun p => F (decompMap Bm lam (a i₀) (b i₀) p)) (γγ.prod (γk.prod γk)) := by
    refine Integrable.mono' (hQi.norm.mul_prod (integrable_const (1 : ℝ)))
      (hFm.comp (decompMap_measurable Bm lam _ _)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖Q p.1 * (S₁.indicator 1 _ - S₂.indicator 1 _)‖ ≤ ‖Q p.1‖ * 1
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> norm_num
  rw [step1, integral_prod _ hint]
  have inner : ∀ q : ℝ × ℝ, ∫ yz, F (decompMap Bm lam (a i₀) (b i₀) (q, yz)) ∂(γk.prod γk) =
      Q q * ((γk.prod γk).real {p | ∀ j, t j - δ ≤ Matrix.mulVec Bm p.1 j +
          (a i₀ j * q.1 + b i₀ j * q.2) + √lam * p.2 j} -
        (γk.prod γk).real {p | ∀ j, t j ≤ Matrix.mulVec Bm p.1 j +
          (a i₀ j * q.1 + b i₀ j * q.2) + √lam * p.2 j}) := fun q => by
    have hWm : Measurable (W q) := measurable_pi_lambda _ fun j =>
      ((((measurable_pi_apply j).comp hMv).comp measurable_fst |>.add
        measurable_const)).add (((measurable_pi_apply j).comp measurable_snd).const_mul _)
    have hT₁ := (hS₁.preimage hWm)
    have hT₂ := (hS₂.preimage hWm)
    have e : (fun yz => F (decompMap Bm lam (a i₀) (b i₀) (q, yz))) =
        fun yz => Q q * ((W q ⁻¹' S₁).indicator 1 yz - (W q ⁻¹' S₂).indicator 1 yz) := by
      funext yz; simp only [F, decompMap, W]; rfl
    have i₁ : Integrable ((W q ⁻¹' S₁).indicator (1 : (Fin k → ℝ) × (Fin k → ℝ) → ℝ))
        (γk.prod γk) := (integrable_const (1 : ℝ)).indicator hT₁
    have i₂ : Integrable ((W q ⁻¹' S₂).indicator (1 : (Fin k → ℝ) × (Fin k → ℝ) → ℝ))
        (γk.prod γk) := (integrable_const (1 : ℝ)).indicator hT₂
    rw [e, integral_const_mul, integral_sub i₁ i₂, integral_indicator_one hT₁,
      integral_indicator_one hT₂]
    rfl
  simp_rw [inner]
  have := orthant_row_lip γk (fun y => Matrix.mulVec Bm y) hMv hl t ea eb hab (a i₀) (b i₀) hδ
  rw [Fintype.card_fin] at this
  exact this

end Section811
end OrdinaryWildThreeHalves
