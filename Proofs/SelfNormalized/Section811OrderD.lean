/-
  §8.11, the order-`d` Edgeworth weight on the Gaussian pair space.
  `edgeρd d x = Σ_{|T| ≤ d} Π_{i∈T} qᵢ(xᵢ)` (the degree-`d` truncation of `Π(1 + qᵢ)`).
  * `edgeworth_vector_d`: its transform is exactly `(Π e^{E Uᵢ²/2}) · lowSum d (E Uᵢ³/6)`.
-/
import SelfNormalized.Section811OrderDAlg
import SelfNormalized.Section811VectorW6

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The order-`d` Edgeworth weight. -/
def edgeρd (ν : ProbabilityMeasure ℝ) (d : ℕ) {n : ℕ} (x : Fin n → ℝ × ℝ) : ℝ :=
  lowSum d (fun i => rowWeight (edgeκ ν) (x i))

theorem edgeworth_vector_d (weights : weightClass ν B) (hB : 0 ≤ B) (d : ℕ) {n : ℕ}
    (s r : Fin n → ℂ) :
    ∫ x : Fin n → ℝ × ℝ, (edgeρd ν d x : ℂ) * ∏ i, gRow ν (s i) (r i) (x i)
      ∂(Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∏ i, Complex.exp ((∫ w, liftRow B (s i) (r i) w ^ 2 ∂(ν : Measure ℝ)) / 2)) *
        lowSum d (fun i => (∫ w, liftRow B (s i) (r i) w ^ 3 ∂(ν : Measure ℝ)) / 6) := by
  classical
  let ms : MeasureSpace (ℝ × ℝ) := ⟨(gaussianReal 0 1).prod (gaussianReal 0 1)⟩
  have sf : SigmaFinite (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (SigmaFinite ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  set E : Fin n → ℝ × ℝ → ℂ := fun l q => gRow ν (s l) (r l) q
  set F : Finset (Fin n) → Fin n → ℝ × ℝ → ℂ := fun T l q =>
    if l ∈ T then (rowWeight (edgeκ ν) q : ℂ) * E l q else E l q
  set 𝒯 := (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d)
  have hpt : ∀ x : Fin n → ℝ × ℝ, (edgeρd ν d x : ℂ) * ∏ i, gRow ν (s i) (r i) (x i) =
      ∑ T ∈ 𝒯, ∏ l, F T l (x l) := fun x => by
    have hF : ∀ T, ∏ l, F T l (x l) = (∏ i ∈ T, (rowWeight (edgeκ ν) (x i) : ℂ)) *
        ∏ l, E l (x l) := by
      intro T
      have : ∀ l, F T l (x l) = (if l ∈ T then (rowWeight (edgeκ ν) (x l) : ℂ) else 1) *
          E l (x l) := fun l => by simp only [F]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hF]
    unfold edgeρd lowSum
    push_cast
    rw [← Finset.sum_mul]
  simp_rw [hpt]
  have iE : ∀ l, Integrable (E l) volume := fun l => gRow_integrable ν (s l) (r l)
  have iF : ∀ T l, Integrable (F T l) volume := fun T l => by
    simp only [F]; split_ifs
    · exact gRow_weight_integrable ν (s l) (r l)
    · exact iE l
  have hvol : (volume : Measure (Fin n → ℝ × ℝ)) =
      Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl
  rw [← hvol, integral_finset_sum _ fun T _ => Integrable.fintype_prod (iF T)]
  simp_rw [integral_fintype_prod_eq_prod]
  have hEl : ∀ l, ∫ q, E l q = Complex.exp ((∫ w, liftRow B (s l) (r l) w ^ 2 ∂(ν : Measure ℝ)) / 2) :=
    fun l => gRow_integral weights hB (s l) (r l)
  have hFl : ∀ T l, ∫ q, F T l q =
      (if l ∈ T then (∫ w, liftRow B (s l) (r l) w ^ 3 ∂(ν : Measure ℝ)) / 6 else 1) *
        Complex.exp ((∫ w, liftRow B (s l) (r l) w ^ 2 ∂(ν : Measure ℝ)) / 2) := fun T l => by
    simp only [F]; split_ifs
    · show ∫ q, (rowWeight (edgeκ ν) q : ℂ) * gRow ν (s l) (r l) q
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
      rw [gRow_weight_integral weights hB]; ring
    · rw [hEl, one_mul]
  simp_rw [hFl, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  unfold lowSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by simp only [Finset.prod_const_one]; ring

/-- One lifted row: `E e^{U} = e^{EU²/2}(1 + EU³/6 + δ)` with `‖δ‖ ≤ (b³/6 + b⁴)² + b⁴`. -/
theorem row_cubic_split (weights : weightClass ν B) (hB : 0 ≤ B) (s r : ℂ) {b : ℝ}
    (hb : b ≤ 1 / 4) (hsb : ‖s‖ * B + ‖r‖ * (B ^ 2 + 1) ≤ b) :
    ∃ δ : ℂ, (∫ w, Complex.exp (liftRow B s r w) ∂(ν : Measure ℝ)) =
        Complex.exp ((∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2) *
          (1 + (∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)) / 6 + δ) ∧
      ‖δ‖ ≤ (b ^ 3 / 6 + b ^ 4) ^ 2 + b ^ 4 := by
  have b0 : 0 ≤ b := (by positivity : (0:ℝ) ≤ ‖s‖ * B + ‖r‖ * (B ^ 2 + 1)).trans hsb
  obtain ⟨L, hL, hLe⟩ := row_log_expansion (ν : Measure ℝ) (liftRow B s r) (liftRow_measurable B s r)
    b0 hb (fun w => (norm_liftRow_le hB s r w).trans hsb) (liftRow_mean weights hB s r)
  set Q := (∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ)) / 2
  set c := (∫ w, liftRow B s r w ^ 3 ∂(ν : Measure ℝ)) / 6
  set z := L - Q
  refine ⟨Complex.exp z - 1 - c, ?_, ?_⟩
  · rw [hL, show L = Q + z by ring, Complex.exp_add]; ring
  · have hc : ‖c‖ ≤ b ^ 3 / 6 := by
      simp only [c, norm_div]
      have := norm_lift_third_le (ν := ν) hB s r hsb
      rw [show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith
    have hzc : ‖z - c‖ ≤ b ^ 4 := by
      have : z - c = L - (Q + c) := by ring
      rw [this]; exact hLe
    have hz : ‖z‖ ≤ b ^ 3 / 6 + b ^ 4 := by
      have := norm_add_le (z - c) c
      rw [sub_add_cancel] at this; linarith
    have hz1 : ‖z‖ ≤ 1 := by
      have : b ^ 3 / 6 + b ^ 4 ≤ 1 := by
        have h3 : b ^ 3 ≤ 1 := pow_le_one₀ b0 (by linarith)
        have h4 : b ^ 4 ≤ 1 := pow_le_one₀ b0 (by linarith)
        nlinarith
      linarith
    have e : Complex.exp z - 1 - c = (Complex.exp z - 1 - z) + (z - c) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hzc)
    exact (Complex.norm_exp_sub_one_sub_id_le hz1).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz 2)

/-- **Order-`d` transform comparison** for the lifted vector. -/
theorem transform_comparison_d (weights : weightClass ν B) (hB : 0 ≤ B) (d : ℕ) {θ : ℝ}
    (hθ : 1 ≤ θ) {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) (b : Fin n → ℝ)
    (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖∑ j, z j * A j i‖ * B + ‖∑ j, z j * R j i‖ * (B ^ 2 + 1) ≤ b i) :
    ‖(∫ w, Complex.exp (∑ j, z j * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n) -
        ∫ x : Fin n → ℝ × ℝ, (edgeρd ν d x : ℂ) *
          ∏ i, gRow ν (∑ j, z j * A j i) (∑ j, z j * R j i) (x i)
          ∂(Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      ‖∏ i, Complex.exp ((∫ w, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) w ^ 2
          ∂(ν : Measure ℝ)) / 2)‖ *
        (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) +
          Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) := by
  classical
  rw [edgeworth_vector_d weights hB d, lift_vector_transform weights A R z]
  set s : Fin n → ℂ := fun i => ∑ j, z j * A j i
  set r : Fin n → ℂ := fun i => ∑ j, z j * R j i
  choose δ hδ hδn using fun i => row_cubic_split (ν := ν) weights hB (s i) (r i) (hb i) (hsb i)
  set G : Fin n → ℂ := fun i => Complex.exp ((∫ w, liftRow B (s i) (r i) w ^ 2 ∂(ν : Measure ℝ)) / 2)
  set c : Fin n → ℂ := fun i => (∫ w, liftRow B (s i) (r i) w ^ 3 ∂(ν : Measure ℝ)) / 6
  have hprod : ∫ w, Complex.exp (∑ i, liftRow B (s i) (r i) (w i)) ∂sample ν n =
      ∏ i, ∫ y, Complex.exp (liftRow B (s i) (r i) y) ∂(ν : Measure ℝ) := by
    simp_rw [Complex.exp_sum]
    let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ)
      (fun i y => Complex.exp (liftRow B (s i) (r i) y)) ms
      (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))
  rw [hprod]
  simp_rw [hδ]
  rw [Finset.prod_mul_distrib, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_prod_sub_lowSum_le d c δ hθ).trans ?_
  have hb0 : ∀ i, 0 ≤ b i := fun i =>
    (by positivity : (0:ℝ) ≤ ‖s i‖ * B + ‖r i‖ * (B ^ 2 + 1)).trans (hsb i)
  have hc : ∀ i, ‖c i‖ ≤ b i ^ 3 / 6 := fun i => by
    simp only [c, norm_div]
    have := norm_lift_third_le (ν := ν) hB (s i) (r i) (hsb i)
    rw [show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith
  have sc : ∑ i, ‖c i‖ ≤ ∑ i, b i ^ 3 / 6 := Finset.sum_le_sum fun i _ => hc i
  have sd : ∑ i, ‖δ i‖ ≤ ∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4) :=
    Finset.sum_le_sum fun i _ => hδn i
  have hθ0 : 0 < θ := by linarith
  refine add_le_add (mul_le_mul (Real.exp_le_exp.mpr sc) ?_ ?_ (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left sc hθ0.le))
      (by positivity))
  · linarith [Real.exp_le_exp.mpr sd]
  · have h0 : (0:ℝ) ≤ ∑ i, ‖δ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (δ i)
    linarith [Real.one_le_exp h0]

end Section811
end OrdinaryWildThreeHalves
