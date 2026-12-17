/-
  (W4) route for the inner strip, linear tilts only. Step 1: the centred row generating function
  `E e^{τW + κ(W²-1)} ≤ M(τ) exp(κ m(τ) + κ²(B²+1)²)`, with the tilted row mean
  `m(τ) = E[e^{τW}(W²-1)]/M(τ)`, and its product over rows.
-/
import SelfNormalized.Section814ErrAssembly

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- The tilted row mean of `W² - 1`. -/
def tiltMean (ν : ProbabilityMeasure ℝ) (τ : ℝ) : ℝ :=
  (∫ w, Real.exp (τ * w) * (w ^ 2 - 1) ∂(ν : Measure ℝ)) / tiltNorm ν τ

/-- **Centred row generating function.** -/
theorem row_quad_mgf_centered {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {τ κ : ℝ} (hκ : |κ| * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (τ * w + κ * (w ^ 2 - 1)) ∂(ν : Measure ℝ) ≤
      tiltNorm ν τ * Real.exp (κ * tiltMean ν τ + κ ^ 2 * (B ^ 2 + 1) ^ 2) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  have hsupp := weight_support weights
  have iA := exp_tilt_integrable weights τ
  have iW := sq_integrable_of_weights weights
  have hTp : 0 < tiltNorm ν τ := tiltNorm_pos ν τ weights
  have iAX : Integrable (fun w : ℝ => Real.exp (τ * w) * (w ^ 2 - 1)) (ν : Measure ℝ) := by
    refine (iA.mul_const (B ^ 2 + 1)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hsupp] with w hw
    have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
      have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hw2 (Real.exp_pos _).le
  have hpt : ∀ᵐ w ∂(ν : Measure ℝ), Real.exp (τ * w + κ * (w ^ 2 - 1)) ≤
      Real.exp (τ * w) * (1 + κ ^ 2 * A₂) + κ * (Real.exp (τ * w) * (w ^ 2 - 1)) := by
    filter_upwards [hsupp] with w hw
    have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
      have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    have hx : |κ * (w ^ 2 - 1)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)).trans hκ
    have e1 := abs_exp_sub_one_sub_id_le hx
    have hx2 : (κ * (w ^ 2 - 1)) ^ 2 ≤ κ ^ 2 * A₂ := by
      rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
    have hex : Real.exp (κ * (w ^ 2 - 1)) ≤ 1 + κ * (w ^ 2 - 1) + κ ^ 2 * A₂ := by
      have := (abs_le.mp e1).2; linarith
    have hA := Real.exp_pos (τ * w)
    rw [Real.exp_add]
    have := mul_le_mul_of_nonneg_left hex hA.le
    nlinarith
  have iL := row_quad_integrable weights τ κ
  have i1 : Integrable (fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂)) (ν : Measure ℝ) :=
    iA.mul_const _
  have i2 : Integrable (fun w : ℝ => κ * (Real.exp (τ * w) * (w ^ 2 - 1))) (ν : Measure ℝ) :=
    iAX.const_mul κ
  have hint := integral_mono_ae iL (i1.add i2) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (f := fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂))
    (g := fun w : ℝ => κ * (Real.exp (τ * w) * (w ^ 2 - 1))) i1 i2, integral_mul_right,
    integral_mul_left] at hint
  have hm : (∫ w, Real.exp (τ * w) * (w ^ 2 - 1) ∂(ν : Measure ℝ)) = tiltNorm ν τ * tiltMean ν τ := by
    unfold tiltMean; field_simp
  rw [hm] at hint
  have hexp := Real.add_one_le_exp (κ * tiltMean ν τ + κ ^ 2 * A₂)
  have := mul_le_mul_of_nonneg_left hexp hTp.le
  unfold tiltNorm at *
  nlinarith

/-- The tilted mean of `Q = Σ aᵢ²(wᵢ² - 1)`. -/
def quadMean (ν : ProbabilityMeasure ℝ) (θ : ℝ) (a : Vec n) : ℝ :=
  ∑ i, a i ^ 2 * tiltMean ν (θ * a i)

/-- **Centred joint generating function.** -/
theorem quad_mgf_centered (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a : Vec n) (hκ : ∀ i, |μ * a i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (θ * linW a w + μ * quadQ a w) ∂sample ν n ≤
      (∏ i, tiltNorm ν (θ * a i)) *
        Real.exp (μ * quadMean ν θ a + μ ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4) := by
  rw [quad_mgf_eq]
  have step : ∀ i, ∫ w, Real.exp ((θ * a i) * w + (μ * a i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) ≤
      tiltNorm ν (θ * a i) * Real.exp ((μ * a i ^ 2) * tiltMean ν (θ * a i) +
        (μ * a i ^ 2) ^ 2 * (B ^ 2 + 1) ^ 2) :=
    fun i => row_quad_mgf_centered weights (hκ i)
  refine (prod_le_prod (fun i _ => (integral_exp_pos (row_quad_integrable weights _ _)).le)
    fun i _ => step i).trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum]
  congr 2
  unfold quadMean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem sq_le_exp_add_exp_neg (y : ℝ) : y ^ 2 ≤ 2 * (Real.exp y + Real.exp (-y)) := by
  rcases le_total 0 y with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    have := Real.exp_pos (-y)
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)
    have := Real.exp_pos y
    nlinarith [neg_sq y]

/-- **Pointwise majorant of `Q² e^{κ|Q|}` by exponentials of `Q`** (centred at `m`). -/
theorem sq_exp_abs_le (q m ε κ : ℝ) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    q ^ 2 * Real.exp (κ * |q|) ≤
      4 / ε ^ 2 * (Real.exp (-(ε * m)) * (Real.exp ((ε + κ) * q) + Real.exp ((ε - κ) * q)) +
        Real.exp (ε * m) * (Real.exp ((-ε + κ) * q) + Real.exp ((-ε - κ) * q))) +
      2 * m ^ 2 * (Real.exp (κ * q) + Real.exp (-κ * q)) := by
  have h1 : q ^ 2 ≤ 2 * (q - m) ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (q - 2 * m)]
  have h2 : (q - m) ^ 2 ≤ 2 * (Real.exp (ε * (q - m)) + Real.exp (-(ε * (q - m)))) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_le_exp_add_exp_neg (ε * (q - m)); nlinarith
  have h3 : Real.exp (κ * |q|) ≤ Real.exp (κ * q) + Real.exp (-κ * q) := by
    rcases abs_cases q with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-κ * q)]
    · rw [h, show κ * -q = -κ * q by ring]; linarith [Real.exp_pos (κ * q)]
  have hE := Real.exp_pos (κ * |q|)
  have h12 : q ^ 2 ≤ 2 * (2 * (Real.exp (ε * (q - m)) + Real.exp (-(ε * (q - m)))) / ε ^ 2) +
      2 * m ^ 2 := by linarith
  have hR0 : 0 ≤ 2 * (2 * (Real.exp (ε * (q - m)) + Real.exp (-(ε * (q - m)))) / ε ^ 2) +
      2 * m ^ 2 := by positivity
  calc q ^ 2 * Real.exp (κ * |q|) ≤
      (2 * (2 * (Real.exp (ε * (q - m)) + Real.exp (-(ε * (q - m)))) / ε ^ 2) + 2 * m ^ 2) *
        (Real.exp (κ * q) + Real.exp (-κ * q)) :=
        mul_le_mul h12 h3 hE.le hR0
    _ = _ := by
        have e1 : Real.exp (ε * (q - m)) * Real.exp (κ * q) =
            Real.exp (-(ε * m)) * Real.exp ((ε + κ) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (ε * (q - m)) * Real.exp (-κ * q) =
            Real.exp (-(ε * m)) * Real.exp ((ε - κ) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e3 : Real.exp (-(ε * (q - m))) * Real.exp (κ * q) =
            Real.exp (ε * m) * Real.exp ((-ε + κ) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e4 : Real.exp (-(ε * (q - m))) * Real.exp (-κ * q) =
            Real.exp (ε * m) * Real.exp ((-ε - κ) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [mul_add (Real.exp (-(ε * m))), mul_add (Real.exp (ε * m)), ← e1, ← e2, ← e3, ← e4]
        ring

/-- **Tilted weighted second moment of `Q`.** With `A = (B²+1)² Σaᵢ⁴` and `m = quadMean`:
`E[e^{θL} Q² e^{κ|Q|}] ≤ Z (e^{κm} + e^{-κm}) (8/ε² e^{(ε+κ)²A} + 2m² e^{κ²A})`. -/
theorem quad_sq_exp_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ : ℝ) (a : Vec n) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hrow : ∀ i, (ε + κ) * a i ^ 2 * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (θ * linW a w) * (quadQ a w ^ 2 * Real.exp (κ * |quadQ a w|)) ∂sample ν n ≤
      (∏ i, tiltNorm ν (θ * a i)) *
        (Real.exp (κ * quadMean ν θ a) + Real.exp (-(κ * quadMean ν θ a))) *
        (8 / ε ^ 2 * Real.exp ((ε + κ) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4)) +
          2 * quadMean ν θ a ^ 2 * Real.exp (κ ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4))) := by
  set m := quadMean ν θ a
  set A := (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4
  set Z := ∏ i, tiltNorm ν (θ * a i)
  have hZ : 0 < Z := tiltNorm_prod_pos ν weights θ a
  have hA : 0 ≤ A := by positivity
  set G : ℝ → Vec n → ℝ := fun μ w => Real.exp (θ * linW a w + μ * quadQ a w)
  have hG : ∀ μ, |μ| ≤ ε + κ → ∫ w, G μ w ∂sample ν n ≤ Z * Real.exp (μ * m + μ ^ 2 * A) :=
    fun μ hμ => by
      have := quad_mgf_centered ν weights θ μ a (fun i => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (a i))]
        calc |μ| * a i ^ 2 * (B ^ 2 + 1) ≤ (ε + κ) * a i ^ 2 * (B ^ 2 + 1) := by gcongr
          _ ≤ 1 := hrow i)
      simpa only [G, A, mul_assoc] using this
  have iG : ∀ μ, Integrable (G μ) (sample ν n) := fun μ => quad_mgf_integrable ν weights θ μ a
  -- six-term majorant
  set ν6 : Fin 6 → ℝ := ![ε + κ, ε - κ, -ε + κ, -ε - κ, κ, -κ]
  set c6 : Fin 6 → ℝ := ![4 / ε ^ 2 * Real.exp (-(ε * m)), 4 / ε ^ 2 * Real.exp (-(ε * m)),
    4 / ε ^ 2 * Real.exp (ε * m), 4 / ε ^ 2 * Real.exp (ε * m), 2 * m ^ 2, 2 * m ^ 2]
  have hpt : ∀ w, Real.exp (θ * linW a w) * (quadQ a w ^ 2 * Real.exp (κ * |quadQ a w|)) ≤
      ∑ k, c6 k * G (ν6 k) w := fun w => by
    have h := sq_exp_abs_le (quadQ a w) m ε κ hε hκ
    have hL := Real.exp_pos (θ * linW a w)
    have := mul_le_mul_of_nonneg_left h hL.le
    refine this.trans (le_of_eq ?_)
    simp only [Fin.sum_univ_six, ν6, c6, G, Matrix.cons_val, Matrix.cons_val_zero, Real.exp_add]
    ring
  have iS : Integrable (fun w => ∑ k, c6 k * G (ν6 k) w) (sample ν n) :=
    integrable_finset_sum (Finset.univ : Finset (Fin 6)) fun k _ => (iG (ν6 k)).const_mul (c6 k)
  have iL : Integrable (fun w => Real.exp (θ * linW a w) *
      (quadQ a w ^ 2 * Real.exp (κ * |quadQ a w|))) (sample ν n) := by
    refine iS.mono'
      (by
        have := quadQ_measurable a; have := linW_measurable a
        exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt w
  refine (integral_mono iL iS hpt).trans ?_
  rw [integral_finset_sum _ fun k _ => (iG (ν6 k)).const_mul (c6 k)]
  simp only [integral_mul_left]
  have hc : ∀ k, 0 ≤ c6 k := fun k => by
    fin_cases k <;> simp [c6] <;> positivity
  have hb : ∀ k, |ν6 k| ≤ ε + κ := fun k => by
    fin_cases k <;> simp [ν6] <;> (rw [abs_le]; constructor <;> linarith)
  have step : ∀ k, c6 k * ∫ w, G (ν6 k) w ∂sample ν n ≤
      c6 k * (Z * Real.exp (ν6 k * m + ν6 k ^ 2 * A)) :=
    fun k => mul_le_mul_of_nonneg_left (hG _ (hb k)) (hc k)
  refine (sum_le_sum fun k _ => step k).trans ?_
  simp only [Fin.sum_univ_six, ν6, c6, Matrix.cons_val, Matrix.cons_val_zero]
  have sq1 : (ε - κ) ^ 2 ≤ (ε + κ) ^ 2 := by nlinarith
  have sq2 : (-ε + κ) ^ 2 ≤ (ε + κ) ^ 2 := by nlinarith
  have sq3 : (-ε - κ) ^ 2 = (ε + κ) ^ 2 := by ring
  have x1 : Real.exp (-(ε * m)) * Real.exp ((ε + κ) * m + (ε + κ) ^ 2 * A) =
      Real.exp (κ * m) * Real.exp ((ε + κ) ^ 2 * A) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have x2 : Real.exp (-(ε * m)) * Real.exp ((ε - κ) * m + (ε - κ) ^ 2 * A) ≤
      Real.exp (-(κ * m)) * Real.exp ((ε + κ) ^ 2 * A) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right sq1 hA]
  have x3 : Real.exp (ε * m) * Real.exp ((-ε + κ) * m + (-ε + κ) ^ 2 * A) ≤
      Real.exp (κ * m) * Real.exp ((ε + κ) ^ 2 * A) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right sq2 hA]
  have x4 : Real.exp (ε * m) * Real.exp ((-ε - κ) * m + (-ε - κ) ^ 2 * A) =
      Real.exp (-(κ * m)) * Real.exp ((ε + κ) ^ 2 * A) := by
    rw [sq3, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have x5 : Real.exp (κ * m + κ ^ 2 * A) = Real.exp (κ * m) * Real.exp (κ ^ 2 * A) := Real.exp_add _ _
  have x6 : Real.exp (-κ * m + (-κ) ^ 2 * A) = Real.exp (-(κ * m)) * Real.exp (κ ^ 2 * A) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc4 : 0 ≤ 4 / ε ^ 2 := by positivity
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 hZ.le) hc4
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x3 hZ.le) hc4
  calc 4 / ε ^ 2 * Real.exp (-(ε * m)) * (Z * Real.exp ((ε + κ) * m + (ε + κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (-(ε * m)) * (Z * Real.exp ((ε - κ) * m + (ε - κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (ε * m) * (Z * Real.exp ((-ε + κ) * m + (-ε + κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (ε * m) * (Z * Real.exp ((-ε - κ) * m + (-ε - κ) ^ 2 * A)) +
        2 * m ^ 2 * (Z * Real.exp (κ * m + κ ^ 2 * A)) +
        2 * m ^ 2 * (Z * Real.exp (-κ * m + (-κ) ^ 2 * A)) =
      4 / ε ^ 2 * (Z * (Real.exp (-(ε * m)) * Real.exp ((ε + κ) * m + (ε + κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (-(ε * m)) * Real.exp ((ε - κ) * m + (ε - κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (ε * m) * Real.exp ((-ε + κ) * m + (-ε + κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (ε * m) * Real.exp ((-ε - κ) * m + (-ε - κ) ^ 2 * A))) +
        2 * m ^ 2 * (Z * Real.exp (κ * m + κ ^ 2 * A)) +
        2 * m ^ 2 * (Z * Real.exp (-κ * m + (-κ) ^ 2 * A)) := by ring
    _ ≤ 4 / ε ^ 2 * (Z * (Real.exp (κ * m) * Real.exp ((ε + κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (-(κ * m)) * Real.exp ((ε + κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (κ * m) * Real.exp ((ε + κ) ^ 2 * A))) +
        4 / ε ^ 2 * (Z * (Real.exp (-(κ * m)) * Real.exp ((ε + κ) ^ 2 * A))) +
        2 * m ^ 2 * (Z * (Real.exp (κ * m) * Real.exp (κ ^ 2 * A))) +
        2 * m ^ 2 * (Z * (Real.exp (-(κ * m)) * Real.exp (κ ^ 2 * A))) := by
        rw [x1, x4, x5, x6]; linarith
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
