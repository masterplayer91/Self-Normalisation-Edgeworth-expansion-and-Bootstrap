/-
  Scalar concentration from characteristic-function bounds on a BOUNDED frequency range.

  For a window `u`, the Esseen bound only uses per-row frequencies `|s| ≤ 1/(u √m)`, so a Cramér
  bound on `[s₀, S]` suffices for windows `u ≥ 1/(S √m)`. This is what a moved coordinate
  `origRow + φ` provides: its characteristic function is within `|s|·E|φ|` of that of the
  `(W, W²)`-coordinate `origRow`, controlled by (M1) only on a bounded range.
-/
import SelfNormalized.Section839IntEsseen
import SelfNormalized.Section839IntChf
set_option maxHeartbeats 2500000

noncomputable section
open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- **Scalar concentration of a normalized iid sum, range-limited Cramér.** -/
theorem sum_concentration_range (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {c s₀ ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hsmall : ∀ s, |s| ≤ s₀ → ‖chf μ s‖ ≤ 1 - c * s ^ 2) {u : ℝ} (hu : 0 < u)
    (hlarge : ∀ s, s₀ ≤ |s| → |s| ≤ 1 / (u * √(m : ℝ)) → ‖chf μ s‖ ≤ ρ) (b : ℝ) :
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
  have hchf : ∀ t, (∫ x, Complex.exp (↑(t * x) * Complex.I) ∂ν) = chf μ (t * (√(m:ℝ))⁻¹) ^ m :=
    fun t => chf_map_sum μ t
  have hpt : ∀ t ∈ Set.Icc (-T) T, ‖chf μ (t * (√(m:ℝ))⁻¹) ^ m‖ ≤ exp (-c * t ^ 2) + ρ ^ m := by
    intro t ht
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
    · have hsS : |s| ≤ 1 / (u * √(m : ℝ)) := by
        have htT : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
        simp only [s, abs_mul, abs_inv, abs_of_pos hsq]
        rw [show 1 / (u * √(m:ℝ)) = T * (√(m:ℝ))⁻¹ by simp only [T]; field_simp]
        exact mul_le_mul_of_nonneg_right htT (inv_nonneg.2 hsq.le)
      have h2 := hlarge s (le_of_lt (not_le.mp h)) hsS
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
      ((hgi.intervalIntegrable).add intervalIntegrable_const) (fun t ht => hpt t ht)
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

/-- **Small frequencies from a Cramér bound on `[b, 2b]`.** -/
theorem small_from_cramer_range (μ : Measure ℝ) [IsProbabilityMeasure μ] {b ρ : ℝ} (hb : 0 < b)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hcr : ∀ s, b ≤ |s| → |s| ≤ 2 * b → ‖chf μ s‖ ≤ ρ) {s : ℝ}
    (hs : |s| ≤ b) :
    ‖chf μ s‖ ≤ 1 - (1 - ρ ^ 2) / (8 * b ^ 2) * s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [chf_zero]
  have hsp : 0 < |s| := abs_pos.mpr hs0
  have hex : ∃ k : ℕ, b ≤ 2 ^ k * |s| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b / |s|) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, by rw [div_lt_iff₀ hsp] at hk; linarith⟩
  classical
  set k := Nat.find hex
  have hk : b ≤ 2 ^ k * |s| := Nat.find_spec hex
  have hk2 : 2 ^ k * |s| ≤ 2 * b := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push_neg at hlt
      have : (2:ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith
  have habs : |2 ^ k * s| = 2 ^ k * |s| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
  have hc := hcr (2 ^ k * s) (by rw [habs]; exact hk) (by rw [habs]; exact hk2)
  have hit := chf_doubling_iter μ s k
  have hρ2 : ‖chf μ (2 ^ k * s)‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have h4 : (4:ℝ) ^ k * s ^ 2 ≤ 4 * b ^ 2 := by
    have : (4:ℝ) ^ k * s ^ 2 = (2 ^ k * |s|) ^ 2 := by
      rw [mul_pow, sq_abs, ← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
    rw [this]
    have h0 : 0 ≤ 2 ^ k * |s| := by positivity
    nlinarith
  have h4p : (0:ℝ) < 4 ^ k := by positivity
  have hgap : (1 - ρ ^ 2) * s ^ 2 / (4 * b ^ 2) ≤ 1 - ‖chf μ s‖ ^ 2 := by
    have h1 : 1 - ρ ^ 2 ≤ 4 ^ k * (1 - ‖chf μ s‖ ^ 2) := by linarith
    have hn1 : ‖chf μ s‖ ≤ 1 := chf_norm_le_one μ s
    have hq : 0 ≤ 1 - ‖chf μ s‖ ^ 2 := by nlinarith [norm_nonneg (chf μ s)]
    have h3 : (1 - ρ ^ 2) * s ^ 2 ≤ (4 ^ k * s ^ 2) * (1 - ‖chf μ s‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s); linarith
    have h6 := mul_le_mul_of_nonneg_right h4 hq
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hn0 := norm_nonneg (chf μ s)
  have hn1 : ‖chf μ s‖ ≤ 1 := chf_norm_le_one μ s
  have : (1 - ρ ^ 2) / (8 * b ^ 2) * s ^ 2 = ((1 - ρ ^ 2) * s ^ 2 / (4 * b ^ 2)) / 2 := by
    ring
  rw [this]
  nlinarith

/-- `‖e^{ia} − e^{ib}‖ ≤ |a − b|`. -/
theorem unit_lip (a b : ℝ) :
    ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
      Complex.exp (↑b * Complex.I) * (Complex.exp (↑(a - b) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  generalize a - b = x
  have hsq : ‖Complex.exp (↑x * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show (↑(Real.cos x) + ↑(Real.sin x) * Complex.I - 1 : ℂ) =
      ↑(Real.cos x - 1) + ↑(Real.sin x) * Complex.I by push_cast; ring]
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : ‖Complex.exp (↑x * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [hsq, sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h2

/-- **Perturbation of a characteristic function.** -/
theorem chf_map_perturb {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f f₀ : α → ℝ} (fm : Measurable f) (f₀m : Measurable f₀)
    (hi : Integrable (fun y => f y - f₀ y) μ) (s : ℝ) :
    ‖chf (μ.map f) s - chf (μ.map f₀) s‖ ≤ |s| * ∫ y, |f y - f₀ y| ∂μ := by
  have hc : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
  unfold chf
  rw [integral_map fm.aemeasurable hc.aestronglyMeasurable,
    integral_map f₀m.aemeasurable hc.aestronglyMeasurable]
  have i1 : Integrable (fun y => Complex.exp (↑(s * f y) * Complex.I)) μ :=
    Integrable.mono' (integrable_const 1) ((hc.measurable.comp fm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have i2 : Integrable (fun y => Complex.exp (↑(s * f₀ y) * Complex.I)) μ :=
    Integrable.mono' (integrable_const 1) ((hc.measurable.comp f₀m).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi.abs.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
  have key : ‖Complex.exp (↑(s * f y) * Complex.I) - Complex.exp (↑(s * f₀ y) * Complex.I)‖ ≤
      |s * f y - s * f₀ y| := unit_lip _ _
  simp only
  rw [show |s * f y - s * f₀ y| = |s| * |f y - f₀ y| by rw [← mul_sub, abs_mul]] at key
  exact key

end Section813
end OrdinaryWildThreeHalves
