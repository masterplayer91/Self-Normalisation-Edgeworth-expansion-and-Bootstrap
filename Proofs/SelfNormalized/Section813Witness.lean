/-
  §8.13, the half-sample crossing bound. If the statistic is a function of two independent
  halves, the random width depends only on the first half, and conditionally on the first half
  the statistic has an interval bound `P(|X - s| ≤ δ) ≤ K δ + ξ` (anti-concentration from the
  other half), then the crossing probability with the random width is at most `K E W + ξ`
  (`half_crossing`). Unlike Markov at a fixed band, this costs the expectation of the width
  itself, which is how §8.13 charges an `O(r)` width at `O(r)` crossing cost.
-/
import SelfNormalized.Section813OuterAssembly

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- **Half-sample crossing bound.** -/
theorem half_crossing {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (X : Ω₁ → Ω₂ → ℝ) (hX : Measurable (Function.uncurry X)) (W : Ω₁ → ℝ) (hWm : Measurable W)
    (hW0 : ∀ a, 0 ≤ W a) (hW : Integrable W μ₁) {s K ξ : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hcond : ∀ a, ∀ δ, 0 ≤ δ → μ₂.real {b | |X a b - s| ≤ δ} ≤ K * δ + ξ) :
    (μ₁.prod μ₂).real {q | |X q.1 q.2 - s| ≤ W q.1} ≤ K * (∫ a, W a ∂μ₁) + ξ := by
  have hS : MeasurableSet {q : Ω₁ × Ω₂ | |X q.1 q.2 - s| ≤ W q.1} := by
    refine measurableSet_le ?_ (hWm.comp measurable_fst)
    exact ((hX.sub measurable_const).abs)
  have hint : Integrable (fun a => K * W a + ξ) μ₁ := (hW.const_mul K).add (integrable_const ξ)
  have hnn : ∀ a, 0 ≤ K * W a + ξ := fun a => add_nonneg (mul_nonneg hK (hW0 a)) hξ
  have hle : (μ₁.prod μ₂) {q | |X q.1 q.2 - s| ≤ W q.1} ≤ ENNReal.ofReal (∫ a, (K * W a + ξ) ∂μ₁) := by
    rw [Measure.prod_apply hS, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall hnn)]
    refine lintegral_mono fun a => ?_
    have h := hcond a (W a) (hW0 a)
    rw [Measure.real] at h
    have hfin : μ₂ (Prod.mk a ⁻¹' {q : Ω₁ × Ω₂ | |X q.1 q.2 - s| ≤ W q.1}) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h
  have hfin : (μ₁.prod μ₂) {q | |X q.1 q.2 - s| ≤ W q.1} ≠ ⊤ := measure_ne_top _ _
  have heq : ∫ a, (K * W a + ξ) ∂μ₁ = K * (∫ a, W a ∂μ₁) + ξ := by
    rw [integral_add (hW.const_mul K) (integrable_const ξ), integral_const_mul]; simp
  rw [Measure.real, ← heq, ← ENNReal.toReal_ofReal (integral_nonneg hnn)]
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hle

end Section811
end OrdinaryWildThreeHalves
