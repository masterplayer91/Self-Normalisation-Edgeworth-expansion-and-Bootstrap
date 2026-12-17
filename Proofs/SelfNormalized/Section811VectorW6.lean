/-
  §8.11, (W6) for the vector of lifted statistics of an intersection `J`.
  For `Y_j = Σᵢ (A_ji wᵢ + R_ji (wᵢ² - 1))`, `j ∈ Fin k`, and complex `z`:
  * `lift_vector_transform`: `E e^{Σ_j z_j Y_j} = E e^{Σᵢ U_i}` with the lift rows
    `Uᵢ = sᵢ W + rᵢ (W² - 1)`, `sᵢ = Σ_j z_j A_ji`, `rᵢ = Σ_j z_j R_ji`;
  * `vector_W6`: hence the transform of the lifted vector equals the Gaussian pair integral times
    `1 + Σ E Uᵢ³/6` up to `‖Gaussian part‖ ((Σ bᵢ³/6 + Σ bᵢ⁴)² + Σ bᵢ⁴)`.
  This is the multivariate input that `relative_orthant_of_transforms` needs on the low band.
-/
import SelfNormalized.Section811StripBound

open MeasureTheory Real Finset Complex ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem cut_all_ae {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (n : ℕ) :
    ∀ᵐ w ∂sample ν n, ∀ i, cut B (w i) = w i := by
  rw [ae_all_iff]; intro i
  exact coord_ae (P := fun y => cut B y = y) ((cut_ae_eq weights).mono fun y hy => hy) i

theorem lift_vector_transform {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) :
    ∫ w, Complex.exp (∑ j, z j * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n =
      ∫ w, Complex.exp (∑ i, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) (w i))
        ∂sample ν n := by
  refine integral_congr_ae ((cut_all_ae weights n).mono fun w hw => ?_)
  simp only
  congr 1
  unfold liftRow liftSum
  simp_rw [hw]
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(W6) for the lifted vector.** -/
theorem vector_W6 {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖∑ j, z j * A j i‖ * B + ‖∑ j, z j * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, Complex.exp (∑ j, z j * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n) -
        (∏ i, ∫ p : ℝ × ℝ, Complex.exp ((∑ j, z j * A j i) * p.1 + (∑ j, z j * R j i) *
          (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * p.1 +
          ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ)
            : ℂ) * p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) *
        (1 + ∑ i, (∫ y, liftRow B (∑ j, z j * A j i) (∑ j, z j * R j i) y ^ 3
          ∂(ν : Measure ℝ)) / 6)‖ ≤
      ‖∏ i, ∫ p : ℝ × ℝ, Complex.exp ((∑ j, z j * A j i) * p.1 + (∑ j, z j * R j i) *
          (((∫ w, w ^ 3 ∂(ν : Measure ℝ) : ℝ) : ℂ) * p.1 +
          ((Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) : ℝ)
            : ℂ) * p.2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) := by
  rw [lift_vector_transform weights A R z]
  exact lifted_W6 weights hB (fun i => ∑ j, z j * A j i) (fun i => ∑ j, z j * R j i) b hb hsb hsmall

end Section811
end OrdinaryWildThreeHalves
