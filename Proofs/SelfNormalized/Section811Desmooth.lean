/-
  §8.11, Lemma 8.11.2, "It remains to remove the noise": relative de-smoothing of a fitted
  orthant probability at zero real tilt, using Debraj's Section 2 result
  `SelfNormalized.WildFourier.relative_orthant_faces` and the all-band transform bound of
  Lemma 8.11.1 (`fitted_transform_all_bands`).

  * `charFun_fitted`: the characteristic function of a fitted coordinate `Σ aᵢ wᵢ` under the
    multiplier sample is `fittedTransform ν 0 (u • a)`.
  * `fitted_coordinate_damping`: on a retained column (Gram mass `g` on `S`, rows `aᵢ² ≤ A²/n`)
    `‖φ(u)‖ ≤ exp(-c' min(u², N))` with `c' = c g/2`, `N = u₀² n/A²`.
  * `fitted_relative_desmoothing`: the noise of variance `exp(-a)⁴` moves the orthant
    probability by at most `n^{-H} G_J(O)`.
-/
import SelfNormalized.SectionTwoCore
import SelfNormalized.Section811HighBand

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem charFun_fitted (ν : ProbabilityMeasure ℝ) {n : ℕ} (a : Vec n) (u : ℝ) :
    charFun ((sample ν n).map (fun w : Vec n => ∑ i, a i * w i)) u =
      fittedTransform ν 0 (fun i => u * a i) := by
  have hm : Measurable (fun w : Vec n => ∑ i, a i * w i) := by fun_prop
  rw [charFun_apply_real, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  unfold fittedTransform
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul, integral_const, smul_eq_mul, mul_one, measureReal_univ_eq_one, div_one]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  congr 1
  push_cast
  rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Marginal damping of a retained fitted coordinate** (input of the de-smoothing step). -/
theorem fitted_coordinate_damping (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (a : Vec n) (S : Finset (Fin n)) {g A : ℝ},
      0 ≤ g → 0 < A → 0 < n → g ≤ ∑ i ∈ S, a i ^ 2 → (∀ i ∈ S, a i ^ 2 ≤ A ^ 2 / n) →
      ∀ u : ℝ, ‖charFun ((sample ν n).map (fun w : Vec n => ∑ i, a i * w i)) u‖ ≤
        Real.exp (-(c * g / 2) * min (u ^ 2) ((π / (2 * B)) ^ 2 * n / A ^ 2)) := by
  obtain ⟨c, hc, hall⟩ := fitted_transform_all_bands ν weights hac hB le_rfl
  refine ⟨c, hc, fun {n} a S g A hg hA hn hG hmax u => ?_⟩
  rw [charFun_fitted]
  have key := hall (n := n) 0 (fun i => u * a i) S (G := g) (A := A) (E := u ^ 2) hA
    (sq_nonneg u) hn (fun i _ => by simp) (by
      calc g * u ^ 2 ≤ (∑ i ∈ S, a i ^ 2) * u ^ 2 := mul_le_mul_of_nonneg_right hG (sq_nonneg _)
        _ = ∑ i ∈ S, (u * a i) ^ 2 := by rw [Finset.sum_mul]; congr 1; ext i; ring)
    (fun i hi => by
      have := mul_le_mul_of_nonneg_left (hmax i hi) (sq_nonneg u)
      calc (u * a i) ^ 2 = u ^ 2 * a i ^ 2 := by ring
        _ ≤ u ^ 2 * (A ^ 2 / n) := this
        _ = A ^ 2 * u ^ 2 / n := by ring)
  set m := min (u ^ 2) ((π / (2 * B)) ^ 2 * n / A ^ 2)
  have h0 : 0 ≤ ‖fittedTransform ν 0 (fun i => u * a i)‖ := norm_nonneg _
  have hsq : Real.exp (-(c * (g * m))) = (Real.exp (-(c * g / 2) * m)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at key
  exact (pow_le_pow_iff_left₀ h0 (Real.exp_pos _).le (by norm_num)).mp key

/-- **De-smoothing at relative accuracy** (Lemma 8.11.2, removal of the noise). Retained fitted
coordinates `X_j = Σᵢ a i j wᵢ`, with `w` the multiplier sample pushed forward from `Ω`, and
an independent-or-not noise `Z` of second moment `exp(-a)⁴`. If the smoothing exponent `a` is
below the damping plateau and dominates `(H+1) log n + k D`, the orthant probability changes by
at most `n^{-H} G` whenever `G ≥ exp(-k D)` is the Gaussian orthant lower bound. Faces may be
open or closed. -/
theorem fitted_relative_desmoothing (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (P : Measure Ω)
      [IsProbabilityMeasure P] {m : ℕ} (W : Ω → Vec m) (a : Fin m → J → ℝ) (Z : J → Ω → ℝ)
      (S : J → Finset (Fin m)) (t : J → ℝ) (strict : J → Bool) {g A x n H D G : ℝ},
      Measurable W → P.map W = sample ν m → (∀ j, Integrable (fun ω => (Z j ω) ^ 2) P) →
      0 < g → 0 < A → 0 < m → (∀ j, g ≤ ∑ i ∈ S j, a i j ^ 2) →
      (∀ j, ∀ i ∈ S j, a i j ^ 2 ≤ A ^ 2 / m) →
      0 ≤ x → 0 < n → (∀ j, (∫ ω, (Z j ω) ^ 2 ∂P) ≤ Real.exp (-x) ^ 4) →
      x ≤ (c * g / 2) * ((π / (2 * B)) ^ 2 * m / A ^ 2) →
      Real.exp (-(Fintype.card J : ℝ) * D) ≤ G →
      (Fintype.card J : ℝ) * (Real.exp (1 / 2) *
        ((Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / (c * g / 2)) + 1) + 1) ≤ n →
      (H + 1) * Real.log n + (Fintype.card J : ℝ) * D ≤ x →
      |P.real {ω | ∀ j, SelfNormalized.WildFourier.face (strict j) (t j)
            (∑ i, a i j * W ω i)} -
        P.real {ω | ∀ j, SelfNormalized.WildFourier.face (strict j) (t j)
            (∑ i, a i j * W ω i + Z j ω)}| ≤ n ^ (-H) * G := by
  obtain ⟨c, hc, hdamp⟩ := fitted_coordinate_damping ν weights hac hB
  refine ⟨c, hc, fun {Ω J} _ _ P _ {m} W a Z S t strict {g A x n H D G} hW hlaw hZ hg hA hm
    hG hmax hx hn hvar hplat hlow hpre hbud => ?_⟩
  have hX : ∀ j, Measurable (fun ω => ∑ i, a i j * W ω i) := fun j => by
    have : Measurable (fun w : Vec m => ∑ i, a i j * w i) := by fun_prop
    exact this.comp hW
  refine SelfNormalized.WildFourier.relative_orthant_faces P (fun j ω => ∑ i, a i j * W ω i) Z hX hZ
    t strict (c := c * g / 2) (N := (π / (2 * B)) ^ 2 * m / A ^ 2) (by positivity) hx hn hvar
    (fun j u => ?_) hplat hlow hpre hbud
  have hmap : P.map (fun ω => ∑ i, a i j * W ω i) =
      (sample ν m).map (fun w : Vec m => ∑ i, a i j * w i) := by
    rw [← hlaw, Measure.map_map (by fun_prop) hW]; rfl
  rw [hmap]
  exact hdamp (fun i => a i j) (S j) hg.le hA hm (hG j) (hmax j) u

end Section811
end OrdinaryWildThreeHalves
