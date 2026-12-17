/-
  Scalar concentration of a lifted coordinate with a **fourth-moment floor**: under the all-`v`
  row damping (`hdampT`), `P(|Σᵢ aᵢwᵢ + rᵢ(wᵢ²-1) - t| ≤ κ) ≤ e^{1/2}(κ/√(c S₂) + e^{-c u₁² S₂²/(4 m₄)})`,
  `S₂ = Σ aᵢ²`, `m₄ ≥ Σ aᵢ⁴`. For a standardized column `S₂ = 1`, `m₄ ≈ 1/n`, the floor is `e^{-c'n}`.
  This controls the absolute smoothing terms `√(Σⱼ P(|liftⱼ - t| ≤ δs))` of the lift bound.
-/
import SelfNormalized.Section814PlateauP

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem sample_tilted_zero (ν : ProbabilityMeasure ℝ) (a : Vec n) :
    (sample ν n).tilted (fun w => (0 : ℝ) * linW a w) = sample ν n := by
  have : (fun w : Vec n => (0 : ℝ) * linW a w) = fun _ => 0 := by funext w; simp
  rw [this, tilted_const]

theorem lift_charFun_zero (ν : ProbabilityMeasure ℝ) (a r : Vec n) (ξ : ℝ) :
    ∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n) =
      ((∏ i, tiltNorm ν (0 * a i))⁻¹ : ℝ) *
        (Complex.exp (((-(ξ * ∑ i, r i) : ℝ) : ℂ) * I) *
          ∏ i, quadCF ν (0 * a i) (ξ * a i) (ξ * r i)) := by
  have h := tilted_lift_charFun ν 0 a r ξ
  rwa [sample_tilted_zero] at h

/-- Lower bound for `Σ min((ξaᵢ)², u₁²)` from the second and fourth moments of `a`. -/
theorem sum_min_lift (a : Vec n) (ξ u₁ : ℝ) {m₄ : ℝ} (hm : 0 < m₄) (h4 : ∑ i, a i ^ 4 ≤ m₄) :
    min (ξ ^ 2 * (∑ i, a i ^ 2) / 2) (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄)) ≤
      ∑ i, min ((ξ * a i) ^ 2) (u₁ ^ 2) := by
  have hS0 : 0 ≤ ∑ i, min ((ξ * a i) ^ 2) (u₁ ^ 2) :=
    sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _)
  by_cases hξ : ξ = 0
  · subst hξ
    refine (min_le_left _ _).trans ?_
    simpa using hS0
  have hξ4 : 0 < ξ ^ 4 := by positivity
  have hY : ξ ^ 2 * ∑ i, a i ^ 2 ≤ ∑ i, (ξ * a i) ^ 2 := by
    rw [mul_sum]; exact le_of_eq (sum_congr rfl fun i _ => by ring)
  have hQ : ∑ i, ((ξ * a i) ^ 2) ^ 2 ≤ ξ ^ 4 * m₄ := by
    calc ∑ i, ((ξ * a i) ^ 2) ^ 2 = ξ ^ 4 * ∑ i, a i ^ 4 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ξ ^ 4 * m₄ := mul_le_mul_of_nonneg_left h4 hξ4.le
  have hmain := sum_min_ge4 (fun i => (ξ * a i) ^ 2) (fun i => sq_nonneg _) hY
    (by positivity) hQ (by positivity) (sq_nonneg u₁)
  refine le_trans (le_of_eq ?_) hmain
  have e2 : u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄) =
      u₁ ^ 2 * (ξ ^ 2 * ∑ i, a i ^ 2) ^ 2 / (4 * (ξ ^ 4 * m₄)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [e2, show ξ ^ 2 * (∑ i, a i ^ 2) / 2 = ξ ^ 2 * (∑ i, a i ^ 2) / 2 from rfl]

/-- Characteristic-function profile of a lifted coordinate (untilted). -/
theorem lift_profile4 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) {c u₁ T₀ : ℝ} (hc : 0 ≤ c) (hT₀ : 0 ≤ T₀)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {m₄ : ℝ} (hm : 0 < m₄) (h4 : ∑ i, a i ^ 4 ≤ m₄) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n)‖ ≤
      Real.exp (-(c * (ξ ^ 2 * (∑ i, a i ^ 2) / 2))) +
        Real.exp (-(c * (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄)))) := by
  have hZ := tiltNorm_prod_pos ν weights 0 a
  rw [lift_charFun_zero, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), norm_prod]
  have step : ∀ i, ‖quadCF ν (0 * a i) (ξ * a i) (ξ * r i)‖ ≤
      tiltNorm ν (0 * a i) * Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) :=
    fun i => hdampT _ (by simpa using hT₀) _ _
  have hprod : ∏ i, ‖quadCF ν (0 * a i) (ξ * a i) (ξ * r i)‖ ≤
      (∏ i, tiltNorm ν (0 * a i)) * ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => norm_nonneg _) fun i _ => step i
  have red : (∏ i, tiltNorm ν (0 * a i))⁻¹ * ∏ i, ‖quadCF ν (0 * a i) (ξ * a i) (ξ * r i)‖ ≤
      ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [inv_mul_le_iff₀ hZ]; exact hprod
  refine red.trans ?_
  rw [← Real.exp_sum]
  have hs := sum_min_lift a ξ u₁ hm h4
  have e1 : ∑ i, -(c * min ((ξ * a i) ^ 2) (u₁ ^ 2)) ≤
      -(c * min (ξ ^ 2 * (∑ i, a i ^ 2) / 2) (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄))) := by
    rw [sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hs hc
  refine (Real.exp_le_exp.mpr e1).trans ?_
  rcases min_cases (ξ ^ 2 * (∑ i, a i ^ 2) / 2) (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄)) with
    ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-(c * (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄))))]
  · linarith [Real.exp_pos (-(c * (ξ ^ 2 * (∑ i, a i ^ 2) / 2)))]

/-- **Concentration of a lifted coordinate with a fourth-moment floor.** -/
theorem lift_concentration4 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) {c u₁ T₀ : ℝ} (hc : 0 < c) (hT₀ : 0 ≤ T₀)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hS : 0 < ∑ i, a i ^ 2) {m₄ : ℝ} (hm : 0 < m₄) (h4 : ∑ i, a i ^ 4 ≤ m₄)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    (sample ν n).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (c * ∑ i, a i ^ 2) +
        Real.exp (-(c * (u₁ ^ 2 * (∑ i, a i ^ 2) ^ 2 / (4 * m₄))))) := by
  set S := ∑ i, a i ^ 2
  set F := Real.exp (-(c * (u₁ ^ 2 * S ^ 2 / (4 * m₄))))
  have hF : 0 ≤ F := (Real.exp_pos _).le
  set b := c * S / 2
  have hb : 0 < b := by positivity
  set g : ℝ → ℝ := fun ξ => Real.exp (-(c * (ξ ^ 2 * S / 2))) + F
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have geq : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-b * ξ ^ 2) + F * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have e2 : Real.exp (-(c * (ξ ^ 2 * S / 2))) = Real.exp (-b * ξ ^ 2) := by
      congr 1; simp only [b]; ring
    simp only [g]; rw [e2, add_mul]
    have p2 := Real.exp_pos (-b * ξ ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-b * ξ ^ 2) +
      F * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) := hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' ((Measurable.add (by fun_prop) measurable_const).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact geq ξ)
  have main := gauss_concentration_of_bound (sample ν n) (liftSum_measurable a r) hκ t gint
    (fun ξ => lift_profile4 ν weights a r hc.le hT₀ hdampT hm h4 ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / b) + F * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum geq).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / b) + F * Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / b) / Real.sqrt (π / (κ ^ 2 / 2)) + F) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / b / (π / (κ ^ 2 / 2)) = κ ^ 2 / (c * S) := by
            simp only [b]; field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

end Section811
end OrdinaryWildThreeHalves
