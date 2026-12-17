/-
  Multiplier conditions needed by RetainedFactoryG.ofBlock and CrossData.
  The constants here are obtained for a fixed absolutely continuous multiplier
  law. Uniformity across such laws would require a separate quantitative estimate.
-/
import SelfNormalized.Section816InnerCramer
import SelfNormalized.Section811AllV
import SelfNormalized.Section811W6
import SelfNormalized.DoubleWild

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem weight_bound_pos (hw : weightClass ν B) : 0 < B := by
  by_contra! h
  have hz : (fun y : ℝ => y ^ 2) =ᵐ[(ν : Measure ℝ)] 0 := by
    filter_upwards [hw.2.2] with y hy
    have : y = 0 := abs_nonpos_iff.mp (hy.trans h)
    simp [this]
  have h₁ := integral_congr_ae hz
  rw [hw.2.1] at h₁
  simp at h₁

/-- The determinant of the covariance of (W,W²) is strictly positive. -/
theorem weight_quadratic_det_pos (hw : weightClass ν B) (hac : (ν : Measure ℝ) ≪ volume) :
    0 < (∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ y, y ^ 3 ∂(ν : Measure ℝ)) ^ 2 := by
  let m := ∫ y, y ^ 3 ∂(ν : Measure ℝ)
  have hp := quadGap_pos ν hw hac 0 (a := -m) (b := 1) (Or.inr one_ne_zero)
  simp only [quadGap, tiltNorm_zero, zero_mul, Real.exp_zero, one_mul] at hp
  have i₁ : Integrable (fun y : ℝ => y) (ν : Measure ℝ) := by
    simpa using weight_pow_integrable hw 1
  have i₂ := weight_pow_integrable hw 2
  have i₃ := weight_pow_integrable hw 3
  have i₄ := weight_pow_integrable hw 4
  have h₁ : (∫ y, qPhase (-m) 1 y ∂(ν : Measure ℝ)) = 1 := by
    simp only [qPhase, one_mul]
    rw [integral_add (i₁.const_mul (-m)) i₂, integral_const_mul, hw.1, hw.2.1]
    ring
  have h₂ : (∫ y, qPhase (-m) 1 y ^ 2 ∂(ν : Measure ℝ)) =
      (∫ y, y ^ 4 ∂(ν : Measure ℝ)) - m ^ 2 := by
    have eq : ∀ y, qPhase (-m) 1 y ^ 2 = y ^ 4 - (2 * m) * y ^ 3 + m ^ 2 * y ^ 2 := by
      intro y
      unfold qPhase
      ring
    simp_rw [eq]
    rw [integral_add (f := fun y : ℝ => y ^ 4 - 2 * m * y ^ 3) (i₄.sub (i₃.const_mul (2 * m))) (i₂.const_mul (m ^ 2)),
      integral_sub i₄ (i₃.const_mul (2 * m)), integral_const_mul, integral_const_mul, hw.2.1]
    unfold m
    ring
  rw [h₁, h₂] at hp
  unfold m at hp
  linarith

/-- The joint Cramér property of the weights follows from absolute continuity.
The small quadratic band uses the existing row damping result. The remaining
band uses the uniform majorant for the squared transform. -/
theorem weight_cramerM1 (hw : weightClass ν B) (hac : (ν : Measure ℝ) ≪ volume) :
    CramerM1 ν := by
  intro ε hε
  obtain ⟨c, v₀, u₁, hc, hv₀, hu₁, hd⟩ :=
    quad_row_damping ν hw hac (weight_bound_pos hw) (T := 0) le_rfl
  let d := min v₀ (ε / 2)
  have hd0 : 0 < d := lt_min hv₀ (by positivity)
  obtain ⟨ρ, hρ, hρ1, hu⟩ := WeightGap.cap_uniform hac hd0
  let r := Real.exp (-(c * min ((ε / 2) ^ 2) (u₁ ^ 2)))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc
    (lt_min (by positivity) (by positivity))))
  have hρ' : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hρ1
  refine ⟨max r (Real.sqrt ρ), (Real.sqrt_nonneg ρ).trans (le_max_right _ _),
    max_lt hr hρ', fun u v huv => ?_⟩
  by_cases hv : d ≤ |v|
  · have h := (WeightGap.quad_sq_le ν hac u v).trans (hu v hv)
    exact ((le_abs_self _).trans (Real.abs_le_sqrt h)).trans (le_max_right _ _)
  · push_neg at hv
    have hv' : |v| ≤ v₀ := hv.le.trans (min_le_left _ _)
    have hu' : ε / 2 ≤ |u| := by linarith [hv.le.trans (min_le_right _ _)]
    have h₂ : (ε / 2) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (by positivity) hu' 2
    have h := hd 0 (by simp) u v hv'
    rw [tiltNorm_zero, one_mul] at h
    exact h.trans ((Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (min_le_min_right _ h₂) hc.le))).trans (le_max_left _ _))

/-- All multiplier-only fields of the retained and crossing factories. -/
theorem inner_weight_constants (hw : DoubleWild.skewWeightClass ν B) :
    0 < B ∧ 0 < (∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ y, y ^ 3 ∂(ν : Measure ℝ)) ^ 2 ∧
    ∃ T₀ c u₁ : ℝ, 0 < T₀ ∧ 0 < c ∧ 0 < u₁ ∧ ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))) :=
  ⟨weight_bound_pos hw.1, weight_quadratic_det_pos hw.1 hw.2.2,
    allv_damping hw.1 hw.2.2 (weight_bound_pos hw.1) (weight_cramerM1 hw.1 hw.2.2)⟩

end Section811
end OrdinaryWildThreeHalves
