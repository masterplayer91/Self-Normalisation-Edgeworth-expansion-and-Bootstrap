/-
  §8.11, Lemma 8.11.2 for the lift: log-transform expansion of
  `E exp(Σᵢ (sᵢ Wᵢ + rᵢ (Wᵢ² - 1)))` for iid multipliers and complex coefficients.
  The rows are taken through `cut B` (equal to `W` almost surely), so the bounds hold everywhere.
  * `lifted_second_moment`: `E U² = s² + 2 s r μ₃ + r² (μ₄ - 1)` for
    `U = s W + r (W² - 1)`, `μ₃ = E W³`, `μ₄ = E W⁴`;
  * `lifted_log_expansion`: `E e^{ΣUᵢ} = exp(Σ (E Uᵢ²/2 + E Uᵢ³/6) + err)`, `‖err‖ ≤ Σ bᵢ⁴`,
    whenever `‖sᵢ‖B + ‖rᵢ‖(B²+1) ≤ bᵢ ≤ 1/4`.
-/
import SelfNormalized.Section811LiftedTransform
import SelfNormalized.Section811LogTransform

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The lifted row through the cut. -/
def liftRow (B : ℝ) (s r : ℂ) (w : ℝ) : ℂ :=
  s * (cut B w : ℂ) + r * ((cut B w : ℂ) ^ 2 - 1)

theorem cut_ae_eq {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) :
    (fun w => cut B w) =ᵐ[(ν : Measure ℝ)] id :=
  (weight_support weights).mono fun w hw => by simp [cut, hw]

theorem liftRow_measurable (B : ℝ) (s r : ℂ) : Measurable (liftRow B s r) := by
  unfold liftRow
  have := (cut_measurable B)
  fun_prop

theorem norm_liftRow_le {B : ℝ} (hB : 0 ≤ B) (s r : ℂ) (w : ℝ) :
    ‖liftRow B s r w‖ ≤ ‖s‖ * B + ‖r‖ * (B ^ 2 + 1) := by
  unfold liftRow
  have hc : |cut B w| ≤ B := abs_cut_cap hB w
  have h1 : ‖(cut B w : ℂ)‖ ≤ B := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc
  have h2 : ‖(cut B w : ℂ) ^ 2 - 1‖ ≤ B ^ 2 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  calc ‖s * (cut B w : ℂ) + r * ((cut B w : ℂ) ^ 2 - 1)‖
      ≤ ‖s * (cut B w : ℂ)‖ + ‖r * ((cut B w : ℂ) ^ 2 - 1)‖ := norm_add_le _ _
    _ = ‖s‖ * ‖(cut B w : ℂ)‖ + ‖r‖ * ‖(cut B w : ℂ) ^ 2 - 1‖ := by rw [norm_mul, norm_mul]
    _ ≤ _ := by gcongr

/-- Moments of the cut multiplier, as complex numbers. -/
theorem cut_moment {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (k : ℕ) :
    ∫ w, (cut B w : ℂ) ^ k ∂(ν : Measure ℝ) = ((∫ w, w ^ k ∂(ν : Measure ℝ) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae ((cut_ae_eq weights).mono fun w hw => ?_)
  simp only at hw; simp [hw]

theorem cut_pow_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    Integrable (fun w => (cut B w : ℂ) ^ k) (ν : Measure ℝ) := by
  refine (integrable_const (B ^ k)).mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (Complex.measurable_ofReal.comp (cut_measurable B)).pow_const k |>.aestronglyMeasurable
  · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap hB w) k

theorem liftRow_mean {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (s r : ℂ) : ∫ w, liftRow B s r w ∂(ν : Measure ℝ) = 0 := by
  unfold liftRow
  have i1 : Integrable (fun w => (cut B w : ℂ)) (ν : Measure ℝ) := by
    simpa using cut_pow_integrable (ν := ν) hB 1
  have i2 := cut_pow_integrable (ν := ν) hB 2
  have iC : Integrable (fun w => (cut B w : ℂ) ^ 2 - 1) (ν : Measure ℝ) := i2.sub (integrable_const 1)
  have iA : Integrable (fun w => s * (cut B w : ℂ)) (ν : Measure ℝ) := i1.const_mul s
  have iB : Integrable (fun w => r * ((cut B w : ℂ) ^ 2 - 1)) (ν : Measure ℝ) := iC.const_mul r
  rw [integral_add iA iB, integral_const_mul, integral_const_mul,
    integral_sub i2 (integrable_const 1)]
  have m1 := cut_moment weights 1
  have m2 := cut_moment weights 2
  simp only [pow_one] at m1
  rw [m1, m2, weights.1, weights.2.1]
  simp

theorem lifted_second_moment {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (s r : ℂ) :
    ∫ w, liftRow B s r w ^ 2 ∂(ν : Measure ℝ) =
      s ^ 2 + 2 * s * r * ((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) +
        r ^ 2 * (((∫ w, w ^ 4 ∂(ν : Measure ℝ) : ℝ) : ℂ) - 1) := by
  have e : ∀ w, liftRow B s r w ^ 2 = s ^ 2 * (cut B w : ℂ) ^ 2 +
      (2 * s * r) * ((cut B w : ℂ) ^ 3 - (cut B w : ℂ) ^ 1) +
      r ^ 2 * ((cut B w : ℂ) ^ 4 - 2 * (cut B w : ℂ) ^ 2 + 1) := fun w => by
    unfold liftRow; ring
  simp_rw [e]
  have i := fun k => cut_pow_integrable (ν := ν) hB k
  have j3 : Integrable (fun w => (cut B w : ℂ) ^ 3 - (cut B w : ℂ) ^ 1) (ν : Measure ℝ) :=
    (i 3).sub (i 1)
  have j2 : Integrable (fun w => 2 * (cut B w : ℂ) ^ 2) (ν : Measure ℝ) := (i 2).const_mul 2
  have j4' : Integrable (fun w => (cut B w : ℂ) ^ 4 - 2 * (cut B w : ℂ) ^ 2) (ν : Measure ℝ) :=
    (i 4).sub j2
  have j4 : Integrable (fun w => (cut B w : ℂ) ^ 4 - 2 * (cut B w : ℂ) ^ 2 + 1) (ν : Measure ℝ) :=
    j4'.add (integrable_const 1)
  have kA : Integrable (fun w => s ^ 2 * (cut B w : ℂ) ^ 2) (ν : Measure ℝ) := (i 2).const_mul _
  have kB : Integrable (fun w => 2 * s * r * ((cut B w : ℂ) ^ 3 - (cut B w : ℂ) ^ 1))
    (ν : Measure ℝ) := j3.const_mul _
  have kC : Integrable (fun w => r ^ 2 * ((cut B w : ℂ) ^ 4 - 2 * (cut B w : ℂ) ^ 2 + 1))
    (ν : Measure ℝ) := j4.const_mul _
  have kAB : Integrable (fun w => s ^ 2 * (cut B w : ℂ) ^ 2 +
    2 * s * r * ((cut B w : ℂ) ^ 3 - (cut B w : ℂ) ^ 1)) (ν : Measure ℝ) := kA.add kB
  rw [integral_add kAB kC, integral_add kA kB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (i 3) (i 1), integral_add j4' (integrable_const 1),
    integral_sub (i 4) j2, integral_const_mul]
  rw [cut_moment weights 2, cut_moment weights 3, cut_moment weights 1, cut_moment weights 4]
  simp only [pow_one, weights.1, weights.2.1]
  simp; try ring
  all_goals simp

/-- **The lifted log-transform expansion.** -/
theorem lifted_log_expansion {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {n : ℕ} (s r : Fin n → ℂ) (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖s i‖ * B + ‖r i‖ * (B ^ 2 + 1) ≤ b i) :
    ∃ err : ℂ, (∫ w, Complex.exp (∑ i, liftRow B (s i) (r i) (w i)) ∂sample ν n) =
        Complex.exp (∑ i, ((∫ y, liftRow B (s i) (r i) y ^ 2 ∂(ν : Measure ℝ)) / 2 +
          (∫ y, liftRow B (s i) (r i) y ^ 3 ∂(ν : Measure ℝ)) / 6) + err) ∧
      ‖err‖ ≤ ∑ i, b i ^ 4 := by
  have b0 : ∀ i, 0 ≤ b i := fun i => (by positivity : (0:ℝ) ≤ ‖s i‖ * B + ‖r i‖ * (B ^ 2 + 1)).trans (hsb i)
  exact log_transform_expansion (fun _ => (ν : Measure ℝ)) (fun i => liftRow B (s i) (r i))
    (fun i => liftRow_measurable B _ _) b b0 hb
    (fun i w => (norm_liftRow_le hB _ _ w).trans (hsb i)) (fun i => liftRow_mean weights hB _ _)

end Section811
end OrdinaryWildThreeHalves
