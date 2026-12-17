/-
  §8.11, envelopes of the lifted sample transform on the middle and top bands.
  With `αᵢ = Σⱼ aⱼAⱼᵢ`, `γᵢ = Σⱼ aⱼRⱼᵢ`, `βᵢ = -2π Σⱼ ξⱼAⱼᵢ`, `δᵢ = -2π Σⱼ ξⱼRⱼᵢ`:
  * `lift_mid_envelope`: if `|δᵢ| ≤ v₀`, `βᵢ² ≤ u₁²` and `g‖ξ‖² ≤ Σ βᵢ²` (Gram event), then
    `‖T_lift‖ ≤ e^{qf(a)/2} K_mid e^{-cg‖ξ‖²}`;
  * `lift_top_envelope`: always `‖T_lift‖ ≤ e^{qf(a)/2} K_top`.
-/
import SelfNormalized.Section811Envelope

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The tilt excess of the sample transform over `e^{qf(a)/2}`. -/
def tiltExcess (ν : ProbabilityMeasure ℝ) (B : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) : ℝ :=
  Real.exp (∑ i, (|∑ j, a j * A j i| * |∑ j, a j * R j i| * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
    2 / 9 * |∑ j, a j * A j i| ^ 3 * B ^ 3))

theorem lift_top_envelope (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1) (ξ : EuclideanSpace ℝ (Fin k)) :
    ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        (tiltExcess ν B A R a * Real.exp ((∑ i, |∑ j, a j * R j i|) * (B ^ 2 + 1))) := by
  rw [lift_transform_cRow]
  refine (vector_trivial weights _ _ _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_tiltNorm_qf weights A R a hα) (Real.exp_pos _).le

theorem lift_mid_envelope (weights : weightClass ν B) (hB : 0 ≤ B) {T c v₀ u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (hαT : ∀ i, |∑ j, a j * A j i| ≤ T)
    (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1) {g : ℝ} (ξ : EuclideanSpace ℝ (Fin k))
    (hδ : ∀ i, |∑ j, (-(2 * π * ξ j)) * R j i| ≤ v₀)
    (hβ : ∀ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ u₁ ^ 2)
    (hgram : g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) :
    ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((tiltExcess ν B A R a *
          Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
            Real.exp (c * u₁ ^ 2))) * Real.exp (-(c * g * ‖ξ‖ ^ 2))) := by
  rw [lift_transform_cRow]
  refine (vector_damping weights hB hc hdamp _ _ _ _ hαT hδ).trans ?_
  have hmin : ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2) =
      ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => min_eq_left (hβ i)
  rw [hmin]
  set S := ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2
  set Gm := (∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)
  have hP := prod_tiltNorm_qf weights A R a hα
  have e1 : Real.exp (-(c * S) + Gm) ≤ Real.exp Gm * Real.exp (-(c * g * ‖ξ‖ ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hgram hc
    linarith
  calc (∏ i, tiltNorm ν (∑ j, a j * A j i)) * Real.exp (-(c * S) + Gm)
      ≤ (Real.exp (qf (liftCov ν A R) a / 2) * tiltExcess ν B A R a) *
          (Real.exp Gm * Real.exp (-(c * g * ‖ξ‖ ^ 2))) :=
        mul_le_mul hP e1 (Real.exp_pos _).le (by unfold tiltExcess; positivity)
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
