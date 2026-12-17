/-
  §8.11, the Edgeworth comparison measure for all rows.
  On `(ℝ × ℝ)^n` with the product of standard Gaussian pairs, the signed weight
  `1 + Σᵢ qᵢ(Gᵢ, Zᵢ)` (Hermite weights of `row_edgeworth`) has transform
    `∫ (1 + Σᵢ qᵢ) e^{Σᵢ (sᵢGᵢ + rᵢHᵢ)} = (Πᵢ e^{E Uᵢ²/2}) (1 + Σᵢ E Uᵢ³/6)`,
  which is exactly the target of `lifted_W6` / `vector_W6` (`edgeworth_vector`).
-/
import SelfNormalized.Section811Edgeworth

open MeasureTheory Real Finset Complex ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

section
variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The Edgeworth coefficients of `ν`. -/
def edgeκ (ν : ProbabilityMeasure ℝ) : Fin 4 → ℝ := fun a =>
  (Nat.choose 3 a : ℝ) * liftM ν a (3 - a) /
    (6 * Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) ^ (3 - (a : ℕ)))

/-- The Gaussian pair exponential of one row. -/
def gRow (ν : ProbabilityMeasure ℝ) (s r : ℂ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (s * q.1 + r * (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * q.1 +
    ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ) : ℂ)
      * q.2))

theorem gRow_eq (ν : ProbabilityMeasure ℝ) (s r : ℂ) (q : ℝ × ℝ) :
    gRow ν s r q = Complex.exp ((s + r * ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ)) * q.1 +
      (r * ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ) : ℂ)) * q.2) := by
  unfold gRow; congr 1; ring

theorem gRow_integrable (ν : ProbabilityMeasure ℝ) (s r : ℂ) :
    Integrable (gRow ν s r) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have := (he_exp_integrable 0 (s + r * ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ))).mul_prod
    (he_exp_integrable 0 (r * ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ) : ℂ)))
  refine this.congr (ae_of_all _ fun q => ?_)
  simp only [he]; rw [gRow_eq, Complex.exp_add]; push_cast; ring

theorem gRow_weight_integrable (ν : ProbabilityMeasure ℝ) (s r : ℂ) :
    Integrable (fun q => (rowWeight (edgeκ ν) q : ℂ) * gRow ν s r q)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine (rowWeight_integrable (edgeκ ν) (s + r * ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ))
    (r * ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ) : ℂ))).congr (ae_of_all _ fun q => ?_)
  simp only; rw [gRow_eq]

theorem gRow_integral (weights : weightClass ν B) (hB : 0 ≤ B) (s r : ℂ) :
    ∫ q, gRow ν s r q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) :=
  lift_gaussian_row weights hB s r

theorem gRow_weight_integral (weights : weightClass ν B) (hB : 0 ≤ B) (s r : ℂ) :
    ∫ q, (rowWeight (edgeκ ν) q : ℂ) * gRow ν s r q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) *
        ((∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)) / 6) := by
  have h := row_edgeworth weights hB s r
  have e : ∀ q : ℝ × ℝ, ((1 + rowWeight (edgeκ ν) q : ℝ) : ℂ) * gRow ν s r q =
      gRow ν s r q + (rowWeight (edgeκ ν) q : ℂ) * gRow ν s r q := fun q => by push_cast; ring
  have h' : ∫ q, ((1 + rowWeight (edgeκ ν) q : ℝ) : ℂ) * gRow ν s r q
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) *
        (1 + (∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)) / 6) := h
  simp_rw [e] at h'
  rw [integral_add (gRow_integrable ν s r) (gRow_weight_integrable ν s r),
    gRow_integral weights hB] at h'
  linear_combination h'

/-- **The Edgeworth comparison measure reproduces the (W6) target.** -/
theorem edgeworth_vector (weights : weightClass ν B) (hB : 0 ≤ B) {n : ℕ} (s r : Fin n → ℂ) :
    ∫ x : Fin n → ℝ × ℝ, ((1 + ∑ i, rowWeight (edgeκ ν) (x i) : ℝ) : ℂ) *
        ∏ i, gRow ν (s i) (r i) (x i)
      ∂(Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∏ i, Complex.exp ((∫ w, liftRow B (s i) (r i) w ^ 2 ∂(ν : Measure ℝ)) / 2)) *
        (1 + ∑ i, (∫ w, liftRow B (s i) (r i) w ^ 3 ∂(ν : Measure ℝ)) / 6) := by
  classical
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  have sf : SigmaFinite (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  set E : Fin n → ℝ × ℝ → ℂ := fun l q => gRow ν (s l) (r l) q
  set F : Fin n → Fin n → ℝ × ℝ → ℂ := fun i l q =>
    if l = i then (rowWeight (edgeκ ν) q : ℂ) * E l q else E l q
  have hpt : ∀ x : Fin n → ℝ × ℝ, ((1 + ∑ i, rowWeight (edgeκ ν) (x i) : ℝ) : ℂ) *
      ∏ i, gRow ν (s i) (r i) (x i) = ∏ l, E l (x l) + ∑ i, ∏ l, F i l (x l) := fun x => by
    have hF : ∀ i, ∏ l, F i l (x l) = (rowWeight (edgeκ ν) (x i) : ℂ) * ∏ l, E l (x l) := by
      intro i
      have : ∀ l, F i l (x l) = (if l = i then (rowWeight (edgeκ ν) (x l) : ℂ) else 1) *
          E l (x l) := fun l => by simp only [F]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    simp_rw [hF]
    push_cast
    rw [← Finset.sum_mul]; ring
  simp_rw [hpt]
  have iE : ∀ l, Integrable (E l) volume := fun l => gRow_integrable ν (s l) (r l)
  have iF : ∀ i l, Integrable (F i l) volume := fun i l => by
    simp only [F]; split_ifs
    · exact gRow_weight_integrable ν (s l) (r l)
    · exact iE l
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  rw [← hvol]
  rw [integral_add (Integrable.fintype_prod iE)
      (integrable_finset_sum _ fun i _ => Integrable.fintype_prod (iF i)),
    integral_finset_sum _ fun i _ => Integrable.fintype_prod (iF i),
    integral_fintype_prod_eq_prod]
  simp_rw [integral_fintype_prod_eq_prod]
  have hEl : ∀ l, ∫ q, E l q = Complex.exp ((∫ w, liftRow B (s l) (r l) w ^ 2 ∂(ν : Measure ℝ)) / 2) :=
    fun l => gRow_integral weights hB (s l) (r l)
  have hFl : ∀ i l, ∫ q, F i l q =
      (if l = i then (∫ w, liftRow B (s l) (r l) w ^ 3 ∂(ν : Measure ℝ)) / 6 else 1) *
        Complex.exp ((∫ w, liftRow B (s l) (r l) w ^ 2 ∂(ν : Measure ℝ)) / 2) := fun i l => by
    simp only [F]; split_ifs
    · show ∫ q, (rowWeight (edgeκ ν) q : ℂ) * gRow ν (s l) (r l) q
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
      rw [gRow_weight_integral weights hB]; ring
    · rw [hEl, one_mul]
  simp_rw [hEl, hFl, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _)]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Transform comparison on the low band.** The joint transform of the lifted statistics of an
intersection is within `‖Π e^{E Uᵢ²/2}‖ ((Σ bᵢ³/6 + Σ bᵢ⁴)² + Σ bᵢ⁴)` of the transform of the
Edgeworth comparison measure, at the same (complex) frequency. -/
theorem transform_comparison (weights : weightClass ν B) (hB : 0 ≤ B)
    {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖∑ j, z j * A j i‖ * B + ‖∑ j, z j * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, Complex.exp (∑ j, z j * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n) -
        ∫ x : Fin n → ℝ × ℝ, ((1 + ∑ i, rowWeight (edgeκ ν) (x i) : ℝ) : ℂ) *
          ∏ i, gRow ν (∑ j, z j * A j i) (∑ j, z j * R j i) (x i)
          ∂(Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      ‖∏ i, Complex.exp ((∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 2
          ∂(ν : Measure ℝ)) / 2)‖ *
        (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) := by
  rw [edgeworth_vector weights hB]
  have := vector_W6 weights hB A R z b hb hsb hsmall
  simp only [lift_gaussian_row weights hB] at this
  exact this

end

end Section811
end OrdinaryWildThreeHalves
