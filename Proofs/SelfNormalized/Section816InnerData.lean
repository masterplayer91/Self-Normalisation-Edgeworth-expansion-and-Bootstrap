/-
  Explicit sample-size threshold for the clamped parent. The same cutoff
  used for W4 gives concentration of the clamped means and pair products.
-/
import SelfNormalized.Section816InnerRegime

open MeasureTheory Real

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section811

variable {B C T₀ h D M M₆ τ : ℝ} {n : ℕ}

def innerSize (B C T₀ h M M₆ : ℝ) : ℝ :=
  max 400 (max (32 * (1 + M) / h ^ 2)
    (8 * (1 + 4 * |M₆| / h) ^ 2 / innerCap B C T₀ h))

theorem innerSize_bounds (hB : 1 ≤ B) (hC : 1 ≤ C) (hT : 0 < T₀) (hD : 1 ≤ D)
    (hh : 0 < h) (hτ : 0 < τ) (hn : 0 < n)
    (he : D * (8 * τ ^ 2 / n) = innerCap B C T₀ h)
    (hs : innerSize B C T₀ h M M₆ * D ≤ (n : ℝ)) :
    400 * D ≤ (n : ℝ) ∧ 32 * (1 + M) * D ≤ (n : ℝ) * h ^ 2 ∧ 1 + 4 * |M₆| / h ≤ τ := by
  have hD' : 0 < D := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := innerCap_pos hB hC hT hh
  rw [innerSize, max_mul_of_nonneg _ _ hD'.le, max_mul_of_nonneg _ _ hD'.le,
    max_le_iff, max_le_iff] at hs
  rcases hs with ⟨a, b, c⟩
  refine ⟨a, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at b
    exact b
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc, ← he] at c
    have ht : 8 * (1 + 4 * |M₆| / h) ^ 2 * D ≤ 8 * τ ^ 2 * D := by
      convert c using 1
      field_simp; ring
    have hl := le_of_mul_le_mul_right ht hD'
    nlinarith

theorem innerSize_bias (hh : 0 < h) (hu : h ≤ 1 / 8) (hl : 1 + 4 * |M₆| / h ≤ τ) :
    (h + 4 * M₆ / τ ^ 4) + (h + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2 := by
  have hτ : 1 ≤ τ := le_trans (le_add_of_nonneg_right (by positivity)) hl
  have hτ' : 0 < τ := by linarith
  have hm : 4 * |M₆| ≤ h * τ := by
    have hh' : 4 * |M₆| / h ≤ τ := by linarith
    rw [div_le_iff₀ hh] at hh'
    linarith
  have h₁ : 4 * M₆ / τ ^ 4 ≤ h := by
    rw [div_le_iff₀ (by positivity)]
    have hs : τ ≤ τ ^ 4 := le_self_pow₀ hτ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs hh.le, le_abs_self M₆]
  have h₂ : |M₆ / τ ^ 5| ≤ h := by
    rw [abs_div, abs_of_pos (by positivity : 0 < τ ^ 5), div_le_iff₀ (by positivity)]
    have hs : τ ≤ τ ^ 5 := le_self_pow₀ hτ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs hh.le, abs_nonneg M₆]
  rw [abs_le] at h₂
  nlinarith

theorem innerSize_price (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hh : 0 < h) (hu : h ≤ 1 / 8) (hτ : 1 ≤ τ) (hn : 0 < n)
    (he : D * (8 * τ ^ 2 / n) ≤ innerCap B C T₀ h)
    (hs : 32 * (1 + M) * D ≤ (n : ℝ) * h ^ 2) :
    (∀ m : ℝ, 0 < m → m ≤ 1 + M → Real.exp (-(n * h ^ 2 / (4 * m))) ≤ Real.exp (-(8 * D))) ∧
    (∀ t : ℝ, 0 < t → t ≤ τ ^ 2 → Real.exp (-(n * h / (2 * (2 * t)))) ≤ Real.exp (-(8 * D))) := by
  have hD' : 0 < D := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro m hm hle
    rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hle hD'.le]
  · intro t ht hle
    rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hq := (innerCap_properties hB hC he).1
    have ha : 1 ≤ (B ^ 2 + 1) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg B])
    have hb : 4096 * (D * (8 * τ ^ 2 / n)) ≤ h ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ha)
        (by positivity)) hq
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn'] at hb
    have hh' : h ^ 2 ≤ h := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh' hn'.le, mul_le_mul_of_nonneg_left hle hD'.le,
      show 0 ≤ D * τ ^ 2 by positivity]

theorem innerMoment_lower {p : ℕ} [NeZero p] {P : ProbabilityMeasure (Vec p)} {κ K : ℝ}
    (data : dataClass P M κ K) : 1 ≤ M := by
  let j : Fin p := 0
  obtain ⟨-, h₂, i₄, h₄⟩ := data.1 j
  have i₂ : Integrable (fun z => z j ^ 2) (P : Measure (Vec p)) := by
    by_contra hi
    rw [integral_undef hi] at h₂
    exact zero_ne_one h₂
  have hi : (∫ z, 2 * z j ^ 2 - 1 ∂(P : Measure (Vec p))) ≤
      ∫ z, z j ^ 4 ∂(P : Measure (Vec p)) := by
    exact integral_mono ((i₂.const_mul 2).sub (integrable_const _)) i₄ fun z =>
      by dsimp; nlinarith [sq_nonneg (z j ^ 2 - 1)]
  rw [integral_sub (i₂.const_mul 2) (integrable_const _), integral_const_mul, h₂] at hi
  simp [integral_const, measureReal_def] at hi
  linarith

/-- Quantities chosen once for a fixed multiplier law and a range of levels. -/
structure InnerCuts (ν : ProbabilityMeasure ℝ) (B C h : ℝ) where
  weights : DoubleWild.skewWeightClass ν B
  hC : 1 ≤ C
  hh : 0 < h
  hsmall : h ≤ 1 / 8
  T₀ : ℝ
  c : ℝ
  u : ℝ
  hT : 0 < T₀
  hc : 0 < c
  hu : 0 < u
  damp : ∀ t, |t| ≤ T₀ → ∀ a b : ℝ,
    ‖quadCF ν t a b‖ ≤ tiltNorm ν t * Real.exp (-(c * min (a ^ 2) (u ^ 2)))

namespace InnerCuts
variable {ν : ProbabilityMeasure ℝ}

def ofSkew (hw : DoubleWild.skewWeightClass ν B) (hC : 1 ≤ C) (hh : 0 < h)
    (hu : h ≤ 1 / 8) : InnerCuts ν B C h :=
  Classical.choice (by
    obtain ⟨T₀, c, u, hT, hc, hu', hd⟩ := (inner_weight_constants hw).2.2
    exact ⟨⟨hw, hC, hh, hu, T₀, c, u, hT, hc, hu', hd⟩⟩)

variable (R : InnerCuts ν B C h)

include R in
theorem hB : 1 ≤ B := weight_bound_one R.weights.1

def cutoff : ℝ := innerCut B C R.T₀ h

theorem cutoff_pos : 0 < R.cutoff := innerCut_pos R.hB R.hC R.hT R.hh

include R in
theorem det_pos :
    0 < (∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ y, y ^ 3 ∂(ν : Measure ℝ)) ^ 2 :=
  (inner_weight_constants R.weights).2.1

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
