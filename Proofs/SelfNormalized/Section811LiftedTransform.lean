/-
  §8.11, the lifted fitted transform: product over rows and the Gram damping.
  `liftedTransform ν t u v = E Πᵢ e^{tᵢWᵢ} e^{i(uᵢWᵢ + vᵢWᵢ²)}` (unnormalized), the transform of the
  linear-plus-quadratic lift of the self-normalized columns.
  * `liftedTransform_eq_prod`: it is `Πᵢ quadCF ν tᵢ uᵢ vᵢ`;
  * `sum_min_gram`: `Σ_{i∈S} min(uᵢ², u₁²) ≥ G min(E, u₁² n/A²)` from the Gram/row bounds;
  * `lifted_transform_damping` (Lemma 8.11.1 for the lift): for `|tᵢ| ≤ T`, `|vᵢ| ≤ v₀`,
    `‖φ‖ ≤ (Πᵢ Zᵢ) exp(-c G min(E, u₁² n/A²))`.
-/
import SelfNormalized.Section811Quadratic

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

def liftedTransform (ν : ProbabilityMeasure ℝ) {n : ℕ} (t u v : Vec n) : ℂ :=
  ∫ w : Vec n, ∏ i, (Real.exp (t i * w i) : ℂ) * Complex.exp ((qPhase (u i) (v i) (w i) : ℂ) * I)
    ∂sample ν n

theorem liftedTransform_eq_prod (ν : ProbabilityMeasure ℝ) {n : ℕ} (t u v : Vec n) :
    liftedTransform ν t u v = ∏ i, quadCF ν (t i) (u i) (v i) := by
  let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
  exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ)
    (fun i w => (Real.exp (t i * w) : ℂ) * Complex.exp ((qPhase (u i) (v i) w : ℂ) * I)) ms
    (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))

theorem liftedTransform_eq_exp (ν : ProbabilityMeasure ℝ) {n : ℕ} (t u v : Vec n) :
    liftedTransform ν t u v = ∫ w : Vec n, (Real.exp (∑ i, t i * w i) : ℂ) *
      Complex.exp (((∑ i, (u i * w i + v i * w i ^ 2) : ℝ) : ℂ) * I) ∂sample ν n := by
  unfold liftedTransform
  congr 1; funext w
  rw [Finset.prod_mul_distrib, Real.exp_sum, Complex.ofReal_prod, ← Complex.exp_sum]
  congr 2
  push_cast; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [qPhase]

theorem norm_quadCF_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t u v : ℝ) : ‖quadCF ν t u v‖ ≤ tiltNorm ν t := by
  unfold quadCF tiltNorm
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext w
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem sum_min_gram {n : ℕ} (u : Vec n) (S : Finset (Fin n)) {G A E u₁ : ℝ} (hA : 0 < A)
    (hE : 0 ≤ E) (hn : 0 < n) (hG : G * E ≤ ∑ i ∈ S, u i ^ 2)
    (hmax : ∀ i ∈ S, u i ^ 2 ≤ A ^ 2 * E / n) :
    G * min E (u₁ ^ 2 * n / A ^ 2) ≤ ∑ i ∈ S, min (u i ^ 2) (u₁ ^ 2) := by
  rcases eq_or_lt_of_le hE with hE0 | hEp
  · rw [← hE0, min_eq_left (by positivity), mul_zero]
    exact sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _)
  set r := min 1 (u₁ ^ 2 * n / (A ^ 2 * E))
  have hr0 : 0 ≤ r := le_min zero_le_one (by positivity)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have each : ∀ i ∈ S, r * u i ^ 2 ≤ min (u i ^ 2) (u₁ ^ 2) := by
    intro i hi
    apply le_min
    · exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
    · calc r * u i ^ 2 ≤ u₁ ^ 2 * n / (A ^ 2 * E) * (A ^ 2 * E / n) :=
            mul_le_mul (min_le_right _ _) (hmax i hi) (sq_nonneg _) (by positivity)
        _ = u₁ ^ 2 := by field_simp
  have sum1 : r * (G * E) ≤ ∑ i ∈ S, min (u i ^ 2) (u₁ ^ 2) :=
    calc r * (G * E) ≤ r * ∑ i ∈ S, u i ^ 2 := mul_le_mul_of_nonneg_left hG hr0
      _ = ∑ i ∈ S, r * u i ^ 2 := mul_sum _ _ _
      _ ≤ _ := sum_le_sum each
  rcases lt_or_le G 0 with hG0 | hG0
  · exact (mul_nonpos_of_nonpos_of_nonneg hG0.le (le_min hEp.le (by positivity))).trans
      (sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _))
  have : min E (u₁ ^ 2 * n / A ^ 2) = r * E := by
    simp only [r]
    rw [min_mul_of_nonneg _ _ hEp.le, one_mul]
    congr 1; field_simp; ring
  rw [this]; nlinarith

/-- **Lemma 8.11.1 for the lifted transform.** -/
theorem lifted_transform_damping (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c v₀ u₁ : ℝ, 0 < c ∧ 0 < v₀ ∧ 0 < u₁ ∧ ∀ {n : ℕ} (t u v : Vec n) (S : Finset (Fin n))
      {G A E : ℝ}, 0 < A → 0 ≤ E → 0 < n → (∀ i, |t i| ≤ T) → (∀ i, |v i| ≤ v₀) →
      G * E ≤ ∑ i ∈ S, u i ^ 2 → (∀ i ∈ S, u i ^ 2 ≤ A ^ 2 * E / n) →
      ‖liftedTransform ν t u v‖ ≤
        (∏ i, tiltNorm ν (t i)) * Real.exp (-(c * (G * min E (u₁ ^ 2 * n / A ^ 2)))) := by
  obtain ⟨c, v₀, u₁, hc, hv₀, hu₁, hrow⟩ := quad_row_damping ν weights hac hB hT
  refine ⟨c, v₀, u₁, hc, hv₀, hu₁, fun {n} t u v S G A E hA hE hn ht hv hG hmax => ?_⟩
  rw [liftedTransform_eq_prod, norm_prod]
  have hZ : ∀ i, 0 < tiltNorm ν (t i) := fun i => tiltNorm_pos ν (t i) weights
  have bound : ∀ i, ‖quadCF ν (t i) (u i) (v i)‖ ≤
      tiltNorm ν (t i) * (if i ∈ S then Real.exp (-(c * min (u i ^ 2) (u₁ ^ 2))) else 1) := by
    intro i
    split_ifs
    · exact hrow (t i) (ht i) (u i) (v i) (hv i)
    · rw [mul_one]; exact norm_quadCF_le weights _ _ _
  calc ∏ i, ‖quadCF ν (t i) (u i) (v i)‖
      ≤ ∏ i, (tiltNorm ν (t i) * (if i ∈ S then Real.exp (-(c * min (u i ^ 2) (u₁ ^ 2))) else 1)) :=
        prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => bound i)
    _ = (∏ i, tiltNorm ν (t i)) * ∏ i ∈ S, Real.exp (-(c * min (u i ^ 2) (u₁ ^ 2))) := by
        rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one,
          show (univ.filter fun i => i ∈ S) = S by ext; simp]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (hZ i).le)
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        have := sum_min_gram u S (u₁ := u₁) hA hE hn hG hmax
        have e : ∑ i ∈ S, -(c * min (u i ^ 2) (u₁ ^ 2)) = -(c * ∑ i ∈ S, min (u i ^ 2) (u₁ ^ 2)) := by
          rw [sum_neg_distrib, mul_sum]
        rw [e]
        have := mul_le_mul_of_nonneg_left this hc.le
        linarith

end Section811
end OrdinaryWildThreeHalves
