/-
  §8.12, Lipschitz bound for the Edgeworth correction of an orthant probability.
  `edgeCorr a b κ t = E[(Σᵢ rowWeight κ (Gᵢ, Zᵢ)) · 1{V ≥ t}]` for the Gaussian vector
  `V = rowVec a b`; lowering all thresholds by `δ` changes it by at most
  `Σᵢ Σₐ |κₐ| · k · 3(δ/√λ) · (Σⱼ (|aᵢⱼ| + |bᵢⱼ|)/√λ)³ · E[|Heₐ He₃₋ₐ| (|G| + |Z|)³]`
  (`edgeCorr_lip`), provided each row's complement dominates `λ I`.
-/
import SelfNormalized.Section812Decomp

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem P2_map_eval {n : ℕ} (i : Fin n) :
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun x => x i) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have : (fun x : Fin n → ℝ × ℝ => x i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ => Set.univ) i s) := Set.eval_preimage
  rw [this, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  rw [Finset.prod_eq_one fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact measure_univ, mul_one]

theorem row_integrable {n : ℕ} (i : Fin n) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    Integrable (fun x : Fin n → ℝ × ℝ => f (x i))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [← P2_map_eval i] at hf
  exact hf.comp_measurable (measurable_pi_apply i)

/-- The Edgeworth correction of the orthant `{v ≥ t}`. -/
def edgeCorr {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ : Fin 4 → ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ x, (∑ i, rowWeight κ (x i)) * {v : Fin k → ℝ | ∀ j, t j ≤ v j}.indicator 1 (rowVec a b x)
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The Gaussian moment constant `E[|Heₐ(G) He_b(Z)| (|G| + |Z|)³]`. -/
def heMom (a b : ℕ) : ℝ :=
  ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * (|q.1| + |q.2|) ^ 3
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem edgeCorr_lip {n k : ℕ} (a b : Fin n → Fin k → ℝ) (κ : Fin 4 → ℝ) {lam : ℝ}
    (hl : 0 < lam)
    (hlo : ∀ i₀ : Fin n, ∀ u : Fin k → ℝ, lam * ∑ j, u j ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2))
    (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |edgeCorr a b κ (fun j => t j - δ) - edgeCorr a b κ t| ≤
      ∑ i, ∑ e : Fin 4, |κ e| * (k * (3 * (δ / √lam)) *
        (∑ j, (|a i j / √lam| + |b i j / √lam|)) ^ 3 * heMom e (3 - e)) := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  set S₁ := {v : Fin k → ℝ | ∀ j, t j - δ ≤ v j}
  set S₂ := {v : Fin k → ℝ | ∀ j, t j ≤ v j}
  have hS₁ : MeasurableSet S₁ := orthant_set_measurable id measurable_id _
  have hS₂ : MeasurableSet S₂ := orthant_set_measurable id measurable_id _
  set D : (Fin n → ℝ × ℝ) → ℝ := fun x => S₁.indicator 1 (rowVec a b x) -
    S₂.indicator 1 (rowVec a b x)
  have hDm : Measurable D :=
    ((measurable_const.indicator hS₁).comp (rowVec_measurable a b)).sub
      ((measurable_const.indicator hS₂).comp (rowVec_measurable a b))
  have hDb : ∀ x, ‖D x‖ ≤ 1 := fun x => by
    simp only [D, Set.indicator, Pi.one_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hind : ∀ (S : Set (Fin k → ℝ)), MeasurableSet S →
      Measurable fun x : Fin n → ℝ × ℝ => S.indicator (1 : (Fin k → ℝ) → ℝ) (rowVec a b x) :=
    fun S hS => (measurable_const.indicator hS).comp (rowVec_measurable a b)
  have hindb : ∀ (S : Set (Fin k → ℝ)) x,
      ‖S.indicator (1 : (Fin k → ℝ) → ℝ) (rowVec a b x)‖ ≤ 1 := fun S x => by
    simp only [Set.indicator, Pi.one_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hQi : ∀ (i : Fin n) (e : Fin 4), Integrable (fun x : Fin n → ℝ × ℝ =>
      he e (x i).1 * he (3 - e) (x i).2) P₂ := fun i e =>
    row_integrable i (f := fun q : ℝ × ℝ => he e q.1 * he (3 - e) q.2)
      ((he_mono_integrable e (3 - e) 0 0).congr (ae_of_all _ fun q => by simp))
  have hRi : Integrable (fun x : Fin n → ℝ × ℝ => ∑ i, rowWeight κ (x i)) P₂ := by
    refine integrable_finset_sum _ fun i _ => ?_
    simp only [rowWeight]
    exact integrable_finset_sum _ fun e _ => (hQi i e).const_mul _
  have e1 : edgeCorr a b κ (fun j => t j - δ) - edgeCorr a b κ t =
      ∫ x, ∑ i, ∑ e : Fin 4, κ e * (he e (x i).1 * he (3 - e) (x i).2 * D x) ∂P₂ := by
    unfold edgeCorr
    rw [← integral_sub ((hRi.bdd_mul' ((hind S₁ hS₁).aestronglyMeasurable)
      (ae_of_all _ fun x => hindb S₁ x)).congr (ae_of_all _ fun x => mul_comm _ _))
      ((hRi.bdd_mul' ((hind S₂ hS₂).aestronglyMeasurable)
      (ae_of_all _ fun x => hindb S₂ x)).congr (ae_of_all _ fun x => mul_comm _ _))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [D, rowWeight, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hterm : ∀ (i : Fin n) (e : Fin 4), Integrable (fun x : Fin n → ℝ × ℝ =>
      κ e * (he e (x i).1 * he (3 - e) (x i).2 * D x)) P₂ := fun i e =>
    (((hQi i e).bdd_mul' hDm.aestronglyMeasurable (ae_of_all _ hDb)).congr
      (ae_of_all _ fun x => mul_comm _ _)).const_mul _
  rw [e1, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun e _ => hterm i e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_finset_sum _ fun e _ => hterm i e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [integral_const_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have he3 : (e : ℕ) + (3 - (e : ℕ)) = 3 := by have := e.isLt; omega
  exact rowVec_lip a b i hl (hlo i) t e (3 - e) he3 hδ

/-- If all rows together dominate `Λ I` and each row is `ε`-small, each row's complement dominates
`(Λ - ε) I`. -/
theorem hlo_of_rows {n k : ℕ} (a b : Fin n → Fin k → ℝ) {Λ ε : ℝ}
    (hΛ : ∀ u : Fin k → ℝ, Λ * ∑ j, u j ^ 2 ≤ ∑ i, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2))
    (hε : ∀ i, ∑ j, (a i j ^ 2 + b i j ^ 2) ≤ ε) :
    ∀ i₀ : Fin n, ∀ u : Fin k → ℝ, (Λ - ε) * ∑ j, u j ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, ((∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) := by
  intro i₀ u
  have hs := Finset.add_sum_erase Finset.univ
    (fun i => (∑ j, u j * a i j) ^ 2 + (∑ j, u j * b i j) ^ 2) (Finset.mem_univ i₀)
  have c1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (a i₀)
  have c2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (b i₀)
  have hu : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : (∑ j, u j * a i₀ j) ^ 2 + (∑ j, u j * b i₀ j) ^ 2 ≤ (∑ j, u j ^ 2) * ε := by
    have := hε i₀
    rw [Finset.sum_add_distrib] at this
    nlinarith
  have := hΛ u
  simp only at hs
  nlinarith

/-- The lifted Gaussian vector is a `rowVec` with `aᵢⱼ = Aⱼᵢ + μ₃ Rⱼᵢ`, `bᵢⱼ = σ Rⱼᵢ`. -/
theorem gaussVec_eq_rowVec (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (x : Fin n → ℝ × ℝ) :
    gaussVec ν A R x = rowVec
      (fun i j => A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i) x := by
  funext j
  simp only [gaussVec, rowVec]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The lifted covariance is the sum of the rows' outer products. -/
theorem qf_liftCov_rows (ν : ProbabilityMeasure ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (u : Fin k → ℝ) :
    qf (liftCov ν A R) u = ∑ i, ((∑ j, u j * (A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)) ^ 2 +
      (∑ j, u j * (Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i)) ^ 2) := by
  set μ₃ := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m₄ := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  have hs : Real.sqrt (m₄ - 1 - μ₃ ^ 2) ^ 2 = m₄ - 1 - μ₃ ^ 2 := Real.sq_sqrt hσ
  simp only [qf, liftCov, sq_lin, Finset.mul_sum]
  have r1 : ∀ i, (∑ j, ∑ l, u j * u l * ((A j i + μ₃ * R j i) * (A l i + μ₃ * R l i)) +
      ∑ j, ∑ l, u j * u l * ((Real.sqrt (m₄ - 1 - μ₃ ^ 2) * R j i) *
        (Real.sqrt (m₄ - 1 - μ₃ ^ 2) * R l i))) =
      ∑ j, ∑ l, u j * u l * (A j i * A l i + μ₃ * (A j i * R l i + R j i * A l i) +
        (m₄ - 1) * (R j i * R l i)) := fun i => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : (Real.sqrt (m₄ - 1 - μ₃ ^ 2) * R j i) * (Real.sqrt (m₄ - 1 - μ₃ ^ 2) * R l i) =
        (m₄ - 1 - μ₃ ^ 2) * (R j i * R l i) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hσ]
    rw [this]; ring
  rw [Finset.sum_congr rfl fun i _ => r1 i]
  exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm

end Section811
end OrdinaryWildThreeHalves
