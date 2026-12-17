/-
  Scalar interval concentration for normalized iid sums from characteristic-function bounds:
  if `‖φ(s)‖ ≤ 1 - c s²` for `|s| ≤ s₀` and `‖φ(s)‖ ≤ ρ` for `|s| ≥ s₀`, then
  `P(|Σ Yᵢ/√m - b| ≤ u) ≤ (48/43)(u √(π/c) + 2ρ^m)` for every `u > 0`.
  The floor `ρ^m` is exponentially small: this is the O(1/n) concentration floor of §8.13.1.
-/
import SelfNormalized.Section813Esseen

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- Characteristic function of a measure on `ℝ`. -/
def chf (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ

theorem chf_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (a t : ℝ) :
    (∫ y, Complex.exp (↑(t * (a * ∑ i, y i)) * Complex.I) ∂Measure.pi (fun _ : Fin m => μ)) =
      chf μ (t * a) ^ m := by
  have e : ∀ y : Fin m → ℝ, Complex.exp (↑(t * (a * ∑ i, y i)) * Complex.I) =
      ∏ i, Complex.exp (↑(t * a * y i) * Complex.I) := by
    intro y
    rw [← Complex.exp_sum]; congr 1
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  let ms : ∀ _ : Fin m, MeasureSpace ℝ := fun _ => ⟨μ⟩
  have := @integral_fintype_prod_eq_prod ℂ _ (Fin m) _ (fun _ => ℝ)
    (fun _ x => Complex.exp (↑(t * a * x) * Complex.I)) ms
    (fun _ => inferInstanceAs (SigmaFinite μ))
  calc _ = ∏ _i : Fin m, ∫ x, Complex.exp (↑(t * a * x) * Complex.I) ∂μ := this
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

theorem chf_norm_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖chf μ t‖ ≤ 1 := by
  unfold chf
  calc ‖∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ‖
      ≤ ∫ x, ‖Complex.exp (↑(t * x) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by
      have : ∀ x : ℝ, ‖Complex.exp (↑(t * x) * Complex.I)‖ = 1 :=
        fun x => Complex.norm_exp_ofReal_mul_I _
      simp only [this, MeasureTheory.integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one]

theorem chf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (chf μ) := by
  refine continuous_of_dominated (bound := fun _ => (1:ℝ)) (fun t => ?_) (fun t => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I]
  · exact Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)).mul continuous_const)

theorem pow_le_exp_of_le {x m : ℝ} {k : ℕ} (hk : (k : ℝ) = m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 - x / m) (hm : 0 < m) : q ^ k ≤ exp (-x) := by
  have h1 : q ≤ exp (-(x / m)) := hq.trans (by linarith [add_one_le_exp (-(x / m))])
  calc q ^ k ≤ exp (-(x / m)) ^ k := pow_le_pow_left₀ hq0 h1 k
    _ = exp (-x) := by
      rw [← exp_nat_mul, hk]; congr 1; field_simp; ring

theorem chf_map_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (t : ℝ) :
    (∫ x, Complex.exp (↑(t * x) * Complex.I)
      ∂(Measure.pi (fun _ : Fin m => μ)).map (fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ))) =
      chf μ (t * (√(m:ℝ))⁻¹) ^ m := by
  have hSm : Measurable (fun y : Fin m → ℝ => (∑ i, y i) / √(m : ℝ)) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hc : Continuous fun x : ℝ => Complex.exp (↑(t * x) * Complex.I) := by fun_prop
  rw [integral_map hSm.aemeasurable hc.aestronglyMeasurable]
  rw [← chf_sum μ (m := m) ((√(m:ℝ))⁻¹) t]
  congr 1; funext y
  rw [div_eq_mul_inv, mul_comm (∑ i, y i)]

/-- **Scalar concentration of a normalized iid sum.** -/
theorem sum_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {c s₀ ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hsmall : ∀ s, |s| ≤ s₀ → ‖chf μ s‖ ≤ 1 - c * s ^ 2)
    (hlarge : ∀ s, s₀ ≤ |s| → ‖chf μ s‖ ≤ ρ) {u : ℝ} (hu : 0 < u) (b : ℝ) :
    (Measure.pi (fun _ : Fin m => μ)).real {y | |(∑ i, y i) / √(m : ℝ) - b| ≤ u} ≤
      48 / 43 * (u * √(π / c) + 2 * ρ ^ m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
  set Pm := Measure.pi (fun _ : Fin m => μ)
  set S : (Fin m → ℝ) → ℝ := fun y => (∑ i, y i) / √(m : ℝ)
  have hSm : Measurable S :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  set ν := Pm.map S
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hSm.aemeasurable
  set T := 1 / u
  have hT : 0 < T := by positivity
  have hE := esseen_concentration ν hT b
  have hset : Pm.real {y | |S y - b| ≤ u} = ν.real {x | |x - b| ≤ 1 / T} := by
    have hms : MeasurableSet {x : ℝ | |x - b| ≤ 1 / T} :=
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    rw [map_measureReal_apply hSm hms]
    simp only [T, one_div_one_div]; rfl
  -- characteristic function of ν
  have hchf : ∀ t, (∫ x, Complex.exp (↑(t * x) * Complex.I) ∂ν) = chf μ (t * (√(m:ℝ))⁻¹) ^ m :=
    fun t => chf_map_sum μ t
  -- pointwise majorant
  have hpt : ∀ t, ‖chf μ (t * (√(m:ℝ))⁻¹) ^ m‖ ≤ exp (-c * t ^ 2) + ρ ^ m := by
    intro t
    rw [norm_pow]
    set s := t * (√(m:ℝ))⁻¹
    by_cases h : |s| ≤ s₀
    · have h1 := hsmall s h
      have hs2 : c * s ^ 2 = c * t ^ 2 / m := by
        simp only [s, mul_pow, inv_pow, Real.sq_sqrt hm'.le]; ring
      rw [hs2] at h1
      have := pow_le_exp_of_le (x := c * t ^ 2) (m := m) rfl _ (norm_nonneg _) (by
        rw [show c * t ^ 2 / m = c * t ^ 2 / (m:ℝ) from rfl] at h1; exact h1) hm'
      have hρm : 0 ≤ ρ ^ m := pow_nonneg hρ m
      rw [neg_mul]; linarith
    · have h2 := hlarge s (le_of_lt (not_le.mp h))
      have := pow_le_pow_left₀ (norm_nonneg _) h2 m
      have : 0 < exp (-c * t ^ 2) := exp_pos _
      linarith
  have hgi : Integrable (fun t : ℝ => exp (-c * t ^ 2)) := integrable_exp_neg_mul_sq hc
  have hcont : Continuous fun t => ‖chf μ (t * (√(m:ℝ))⁻¹) ^ m‖ :=
    continuous_norm.comp (((chf_continuous μ).comp (continuous_id.mul continuous_const)).pow m)
  have hint_bound : (∫ t in (-T)..T, ‖∫ x, Complex.exp (↑(t * x) * Complex.I) ∂ν‖) ≤
      √(π / c) + 2 * T * ρ ^ m := by
    simp_rw [hchf]
    have hle := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
      (hcont.intervalIntegrable _ _)
      ((hgi.intervalIntegrable).add intervalIntegrable_const) (fun t _ => hpt t)
    refine hle.trans ?_
    rw [intervalIntegral.integral_add hgi.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hg : (∫ t in (-T)..T, exp (-c * t ^ 2)) ≤ √(π / c) := by
      rw [← integral_gaussian c, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hgi (Filter.Eventually.of_forall fun t => (exp_pos _).le)
    have : (T - -T) * ρ ^ m = 2 * T * ρ ^ m := by ring
    linarith
  rw [hset]
  refine hE.trans ?_
  have hpos : 0 ≤ 48 / (43 * T) := by positivity
  calc 48 / (43 * T) * (∫ t in (-T)..T, ‖∫ x, Complex.exp (↑(t * x) * Complex.I) ∂ν‖)
      ≤ 48 / (43 * T) * (√(π / c) + 2 * T * ρ ^ m) := mul_le_mul_of_nonneg_left hint_bound hpos
    _ = 48 / 43 * (u * √(π / c) + 2 * ρ ^ m) := by simp only [T]; field_simp; ring

end Section813
end OrdinaryWildThreeHalves
