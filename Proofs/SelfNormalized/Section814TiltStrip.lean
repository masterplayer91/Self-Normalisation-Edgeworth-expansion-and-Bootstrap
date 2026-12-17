/-
  Relative strip bound in the multiplier space. Tilting the multipliers by `θ aᵢ wᵢ`, the lifted
  statistic `X = Σ (aᵢwᵢ + rᵢ(wᵢ² - 1))` keeps Gaussian characteristic-function damping
  (`allv_damping`, all `v`), so the Gaussian-kernel concentration inequality applies under the
  tilt; undoing the tilt costs `Z_θ e^{-θ ℓ}` where `ℓ` is a lower bound of `Σ aᵢwᵢ` on the event.
-/
import SelfNormalized.Section811AllV
import SelfNormalized.Section811Concentration
import SelfNormalized.Section812StripMax

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- The linear part `Σ aᵢ wᵢ`. -/
def linW (a : Vec n) (w : Vec n) : ℝ := ∑ i, a i * w i

theorem linW_measurable (a : Vec n) : Measurable (linW a) := by
  unfold linW; fun_prop

/-- The tilting normalizer factorizes. -/
theorem exp_linW_integral (ν : ProbabilityMeasure ℝ) (θ : ℝ) (a : Vec n) :
    ∫ w, Real.exp (θ * linW a w) ∂sample ν n = ∏ i, tiltNorm ν (θ * a i) := by
  have e : (fun w : Vec n => Real.exp (θ * linW a w)) =
      fun w => ∏ i, Real.exp ((θ * a i) * w i) := by
    funext w; unfold linW; rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun i _ => by ring_nf
  rw [e]
  let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
    (fun i w => Real.exp ((θ * a i) * w)) ms
    (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))

theorem tiltNorm_prod_pos (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (θ : ℝ)
    (a : Vec n) : 0 < ∏ i, tiltNorm ν (θ * a i) :=
  prod_pos fun i _ => tiltNorm_pos ν _ weights

theorem exp_linW_integrable (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ : ℝ) (a : Vec n) : Integrable (fun w => Real.exp (θ * linW a w)) (sample ν n) := by
  by_contra h
  have := integral_undef h
  rw [exp_linW_integral] at this
  exact (tiltNorm_prod_pos ν weights θ a).ne' this

/-- The characteristic function of the lifted statistic under the tilt. -/
theorem tilted_lift_charFun (ν : ProbabilityMeasure ℝ) (θ : ℝ) (a r : Vec n) (ξ : ℝ) :
    ∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (fun w => θ * linW a w) =
      ((∏ i, tiltNorm ν (θ * a i))⁻¹ : ℝ) *
        (Complex.exp (((-(ξ * ∑ i, r i) : ℝ) : ℂ) * I) *
          ∏ i, quadCF ν (θ * a i) (ξ * a i) (ξ * r i)) := by
  rw [integral_tilted, exp_linW_integral]
  have h := liftedTransform_eq_prod ν (fun i => θ * a i) (fun i => ξ * a i) (fun i => ξ * r i)
  rw [← h, liftedTransform_eq_exp, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext w
  rw [Complex.real_smul]
  have e1 : Real.exp (θ * linW a w) = Real.exp (∑ i, θ * a i * w i) := by
    unfold linW; rw [mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
  rw [div_eq_inv_mul, e1]
  push_cast
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  unfold liftSum
  push_cast
  simp only [mul_sum, sum_mul]
  ring_nf
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [mul_sum, sum_mul, sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem tilted_lift_profile (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) (θ : ℝ) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (fun w => θ * linW a w)‖ ≤
      if |ξ| ≤ Ξ then Real.exp (-(c * (∑ i, a i ^ 2) * ξ ^ 2))
      else Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
  have hZ := tiltNorm_prod_pos ν weights θ a
  have hz : ∀ i, 0 < tiltNorm ν (θ * a i) := fun i => tiltNorm_pos ν _ weights
  rw [tilted_lift_charFun, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), norm_prod]
  have step : ∀ i, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ ≤
      tiltNorm ν (θ * a i) * Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) :=
    fun i => hdampT _ (hθ i) _ _
  have hprod : ∏ i, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ ≤
      (∏ i, tiltNorm ν (θ * a i)) * ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => norm_nonneg _) fun i _ => step i
  have red : (∏ i, tiltNorm ν (θ * a i))⁻¹ * ∏ i, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ ≤
      ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [inv_mul_le_iff₀ hZ]; exact hprod
  refine red.trans ?_
  split_ifs with hξ
  · rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have : ∀ i, (ξ * a i) ^ 2 ≤ u₁ ^ 2 := fun i => by
      have : ξ ^ 2 ≤ Ξ ^ 2 := by
        rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
      calc (ξ * a i) ^ 2 = ξ ^ 2 * a i ^ 2 := by ring
        _ ≤ Ξ ^ 2 * a i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ _ := ha i
    rw [le_neg, ← sum_neg_distrib]
    simp only [neg_neg, min_eq_left (this _)]
    rw [mul_sum, sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  · push_neg at hξ
    rw [← prod_mul_prod_compl Is]
    have h1 : ∏ i ∈ Is, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) ≤
        Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
      rw [← prod_const]
      refine prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
      apply Real.exp_le_exp.mpr
      have hu : u₁ ^ 2 ≤ (ξ * a i) ^ 2 := by
        have h0 : 0 ≤ u₁ := hu₁.le
        have : u₁ ≤ |ξ * a i| := by
          rw [abs_mul]
          exact (hI i hi).trans (mul_le_mul_of_nonneg_right hξ.le (abs_nonneg _))
        rw [← sq_abs (ξ * a i)]; exact pow_le_pow_left₀ h0 this 2
      rw [min_eq_right hu]
    have h2 : ∏ i ∈ Isᶜ, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) ≤ 1 :=
      prod_le_one (fun i _ => (Real.exp_pos _).le) fun i _ => by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hc.le (le_min (sq_nonneg _) (sq_nonneg _))
    calc _ ≤ Real.exp (-(c * u₁ ^ 2)) ^ Is.card * 1 :=
          mul_le_mul h1 h2 (prod_nonneg fun i _ => (Real.exp_pos _).le)
            (pow_nonneg (Real.exp_pos _).le _)
      _ = _ := mul_one _

theorem tilted_lift_concentration (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) (θ : ℝ) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
    ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  have hρ0 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) := (Real.exp_pos _).le
  set S := ∑ i, a i ^ 2
  set b := c * S
  have hb : 0 < b := mul_pos hc hS
  set g : ℝ → ℝ := fun ξ => if |ξ| ≤ Ξ then Real.exp (-(b * ξ ^ 2)) else Real.exp (-(c * u₁ ^ 2)) ^ Is.card
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have gm : Measurable g := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  have gle : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-b * ξ ^ 2) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have p1 := Real.exp_pos (-(κ ^ 2 / 2) * ξ ^ 2)
    have p2 := Real.exp_pos (-b * ξ ^ 2)
    have p3 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) ^ Is.card := pow_nonneg hρ0 _
    simp only [g]
    split_ifs
    · have : Real.exp (-(b * ξ ^ 2)) = Real.exp (-b * ξ ^ 2) := by ring_nf
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
    · nlinarith
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; split_ifs <;> positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-b * ξ ^ 2) +
      Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) := hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' (gm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact gle ξ)
  have main := gauss_concentration_of_bound ((sample ν n).tilted (fun w => θ * linW a w))
    (liftSum_measurable a r) hκ t gint
    (fun ξ => tilted_lift_profile ν weights a r θ hc hu₁ hdampT hθ ha Is hI ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / b) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum gle).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / b) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / b) / Real.sqrt (π / (κ ^ 2 / 2)) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / b / (π / (κ ^ 2 / 2)) = κ ^ 2 / (2 * b) := by
            field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

/-- **Undoing the tilt.** On an event where `Σ aᵢwᵢ ≥ ℓ`, the untilted probability is at most
`Z_θ e^{-θℓ}` times the tilted one (`θ ≥ 0`). -/
theorem untilt_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (θ : ℝ)
    (a : Vec n) (hθ : 0 ≤ θ) (E : Set (Vec n)) (hE : MeasurableSet E) {ℓ : ℝ}
    (hL : ∀ w ∈ E, ℓ ≤ linW a w) :
    (sample ν n).real E ≤ (∏ i, tiltNorm ν (θ * a i)) * Real.exp (-(θ * ℓ)) *
      ((sample ν n).tilted (fun w => θ * linW a w)).real E := by
  have hZ := tiltNorm_prod_pos ν weights θ a
  have hint := exp_linW_integrable ν weights θ a
  have ht : ((sample ν n).tilted (fun w => θ * linW a w)).real E =
      ∫ w in E, Real.exp (θ * linW a w) / ∏ i, tiltNorm ν (θ * a i) ∂sample ν n := by
    rw [Measure.real, tilted_apply_eq_ofReal_integral' _ hE, exp_linW_integral,
      ENNReal.toReal_ofReal]
    exact setIntegral_nonneg hE fun w _ => by positivity
  rw [ht, integral_div]
  have low : Real.exp (θ * ℓ) * (sample ν n).real E ≤
      ∫ w in E, Real.exp (θ * linW a w) ∂sample ν n := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)))
      hint.integrableOn hE fun w hw => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL w hw) hθ)
  have e : (∏ i, tiltNorm ν (θ * a i)) * Real.exp (-(θ * ℓ)) *
      ((∫ w in E, Real.exp (θ * linW a w) ∂sample ν n) / ∏ i, tiltNorm ν (θ * a i)) =
      Real.exp (-(θ * ℓ)) * ∫ w in E, Real.exp (θ * linW a w) ∂sample ν n := by
    field_simp; ring
  rw [e]
  have h1 : Real.exp (-(θ * ℓ)) * Real.exp (θ * ℓ) = 1 := by
    rw [← Real.exp_add]; simp
  calc (sample ν n).real E = Real.exp (-(θ * ℓ)) * (Real.exp (θ * ℓ) * (sample ν n).real E) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le

/-- The quadratic deviation `Σ aᵢ²(wᵢ² - 1)`. -/
def quadQ (a : Vec n) (w : Vec n) : ℝ := ∑ i, a i ^ 2 * (w i ^ 2 - 1)

theorem quadQ_measurable (a : Vec n) : Measurable (quadQ a) := by
  unfold quadQ; fun_prop

theorem linW_eq_lift (a : Vec n) (t : ℝ) (w : Vec n) :
    linW a w = liftSum a (fun i => -t * a i ^ 2 / 2) w + t / 2 * quadQ a w := by
  unfold linW liftSum quadQ
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **Main part of the relative strip bound for one column.** -/
theorem strip_main (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a : Vec n) (θ : ℝ) (hθ : 0 ≤ θ) {c u₁ T₀ Ξ t η : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (ht : 0 < t) (hη : 0 < η)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) :
    (sample ν n).real {w | |liftSum a (fun i => -t * a i ^ 2 / 2) w - t| ≤ t * η ^ 2 / 2 ∧
        |quadQ a w| ≤ η} ≤
      (∏ i, tiltNorm ν (θ * a i)) * Real.exp (-(θ * (t - t * η / 2 - t * η ^ 2 / 2))) *
        (Real.exp (1 / 2) * (t * η ^ 2 / 2 / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) := by
  set r : Vec n := fun i => -t * a i ^ 2 / 2
  set E := {w : Vec n | |liftSum a r w - t| ≤ t * η ^ 2 / 2 ∧ |quadQ a w| ≤ η}
  have hEm : MeasurableSet E := by
    have m1 : Measurable fun w => |liftSum a r w - t| :=
      ((liftSum_measurable a r).sub measurable_const).abs
    have m2 : Measurable fun w => |quadQ a w| := (quadQ_measurable a).abs
    exact (measurableSet_le m1 measurable_const).inter (measurableSet_le m2 measurable_const)
  have hL : ∀ w ∈ E, t - t * η / 2 - t * η ^ 2 / 2 ≤ linW a w := fun w hw => by
    rw [linW_eq_lift a t w]
    obtain ⟨h1, h2⟩ := hw
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).1
    have : t / 2 * (-η) ≤ t / 2 * quadQ a w := mul_le_mul_of_nonneg_left a2 (by linarith)
    simp only [r] at a1
    nlinarith
  have hu := untilt_le ν weights θ a hθ E hEm hL
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  have hmono : ((sample ν n).tilted (fun w => θ * linW a w)).real E ≤
      ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum a r w - t| ≤ t * η ^ 2 / 2} :=
    measureReal_mono (fun w hw => hw.1)
  have hc' := tilted_lift_concentration ν weights a r θ hc hu₁ hS hdampT hθa ha Is hI
    (by positivity : 0 < t * η ^ 2 / 2) t
  have hpos : 0 ≤ (∏ i, tiltNorm ν (θ * a i)) * Real.exp (-(θ * (t - t * η / 2 - t * η ^ 2 / 2))) :=
    mul_nonneg (tiltNorm_prod_pos ν weights θ a).le (Real.exp_pos _).le
  exact hu.trans (mul_le_mul_of_nonneg_left (hmono.trans hc') hpos)

theorem sq_integrable_of_weights {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) :
    Integrable (fun w : ℝ => w ^ 2) (ν : Measure ℝ) := by
  by_contra h
  have := integral_undef h
  rw [weights.2.1] at this
  exact one_ne_zero this

/-- **Row generating function of the tilted quadratic term.** For `|τ|B ≤ 1`, `|κ|(B²+1) ≤ 1`:
`E e^{τW + κ(W²-1)} ≤ M(τ) exp(κ²(B²+1)² + |κ||τ| 2e B(B²+1))`. -/
theorem row_quad_mgf {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    {τ κ : ℝ} (hτ : |τ| * B ≤ 1) (hκ : |κ| * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (τ * w + κ * (w ^ 2 - 1)) ∂(ν : Measure ℝ) ≤
      tiltNorm ν τ * Real.exp (κ ^ 2 * (B ^ 2 + 1) ^ 2 +
        |κ| * |τ| * (2 * Real.exp 1 * B * (B ^ 2 + 1))) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  set D := |κ| * (2 * |τ| * B * (B ^ 2 + 1))
  have hsupp := weight_support weights
  have iA := exp_tilt_integrable weights τ
  have iW := sq_integrable_of_weights weights
  have hpt : ∀ᵐ w ∂(ν : Measure ℝ), Real.exp (τ * w + κ * (w ^ 2 - 1)) ≤
      Real.exp (τ * w) * (1 + κ ^ 2 * A₂) + κ * (w ^ 2 - 1) + D := by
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
    have hτw : |τ * w| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hτ
    have e2 := Real.abs_exp_sub_one_le hτw
    have hA1 : |(Real.exp (τ * w) - 1) * (κ * (w ^ 2 - 1))| ≤ D := by
      rw [abs_mul, abs_mul]
      have h1 : |Real.exp (τ * w) - 1| ≤ 2 * (|τ| * B) := by
        refine e2.trans ?_; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) (by norm_num)
      calc |Real.exp (τ * w) - 1| * (|κ| * |w ^ 2 - 1|) ≤ (2 * (|τ| * B)) * (|κ| * (B ^ 2 + 1)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
              (by positivity) (by positivity)
        _ = D := by simp only [D]; ring
    have hA := Real.exp_pos (τ * w)
    rw [Real.exp_add]
    have : Real.exp (τ * w) * Real.exp (κ * (w ^ 2 - 1)) ≤
        Real.exp (τ * w) * (1 + κ * (w ^ 2 - 1) + κ ^ 2 * A₂) := mul_le_mul_of_nonneg_left hex hA.le
    have h3 := (abs_le.mp hA1).2
    nlinarith
  have iL : Integrable (fun w => Real.exp (τ * w + κ * (w ^ 2 - 1))) (ν : Measure ℝ) := by
    refine (integrable_const (Real.exp (|τ| * B + |κ| * (B ^ 2 + 1)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hsupp] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
      have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    have a1 : τ * w ≤ |τ| * B := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    have a2 : κ * (w ^ 2 - 1) ≤ |κ| * (B ^ 2 + 1) := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
    linarith
  have i1 : Integrable (fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂)) (ν : Measure ℝ) :=
    iA.mul_const _
  have i2 : Integrable (fun w : ℝ => κ * (w ^ 2 - 1)) (ν : Measure ℝ) :=
    (iW.sub (integrable_const (1 : ℝ))).const_mul κ
  have iR : Integrable (fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂) + κ * (w ^ 2 - 1) + D)
      (ν : Measure ℝ) := (i1.add i2).add (integrable_const D)
  have hint := integral_mono_ae iL iR hpt
  have i3 : Integrable (fun w : ℝ => w ^ 2 - 1) (ν : Measure ℝ) := iW.sub (integrable_const (1 : ℝ))
  have hR : ∫ w, (Real.exp (τ * w) * (1 + κ ^ 2 * A₂) + κ * (w ^ 2 - 1) + D) ∂(ν : Measure ℝ) =
      tiltNorm ν τ * (1 + κ ^ 2 * A₂) + D := by
    rw [integral_add (f := fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂) + κ * (w ^ 2 - 1))
      (g := fun _ => D) (i1.add i2) (integrable_const D),
      integral_add (f := fun w => Real.exp (τ * w) * (1 + κ ^ 2 * A₂))
      (g := fun w => κ * (w ^ 2 - 1)) i1 i2, integral_mul_right, integral_mul_left,
      integral_sub (f := fun w : ℝ => w ^ 2) (g := fun _ => (1 : ℝ)) iW (integrable_const (1 : ℝ)),
      weights.2.1]
    simp [tiltNorm]
  rw [hR] at hint
  -- hint : ∫ ≤ tiltNorm (1 + κ²A₂) + D
  have hT : Real.exp (-1) ≤ tiltNorm ν τ := by
    have := tiltNorm_lower ν (T := |τ|) weights le_rfl hB
    exact (Real.exp_le_exp.mpr (by linarith)).trans this
  have hTp : 0 < tiltNorm ν τ := tiltNorm_pos ν τ weights
  have hD : D ≤ tiltNorm ν τ * (|κ| * |τ| * (2 * Real.exp 1 * B * (B ^ 2 + 1))) := by
    have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hD0 : 0 ≤ D := by positivity
    calc D = D * (Real.exp 1 * Real.exp (-1)) := by rw [e1, mul_one]
      _ ≤ D * (Real.exp 1 * tiltNorm ν τ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (Real.exp_pos 1).le) hD0
      _ = _ := by simp only [D]; ring
  have hexp := Real.add_one_le_exp (κ ^ 2 * A₂ + |κ| * |τ| * (2 * Real.exp 1 * B * (B ^ 2 + 1)))
  have := mul_le_mul_of_nonneg_left hexp hTp.le
  unfold tiltNorm at *
  nlinarith

theorem row_quad_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (τ κ : ℝ) : Integrable (fun w => Real.exp (τ * w + κ * (w ^ 2 - 1))) (ν : Measure ℝ) := by
  refine (integrable_const (Real.exp (|τ| * B + |κ| * (B ^ 2 + 1)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [weight_support weights] with w hw
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
    have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
  have a1 : τ * w ≤ |τ| * B := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have a2 : κ * (w ^ 2 - 1) ≤ |κ| * (B ^ 2 + 1) := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
  linarith

/-- The joint generating function of `(Σ aᵢwᵢ, Q)` factorizes. -/
theorem quad_mgf_eq (ν : ProbabilityMeasure ℝ) (θ μ : ℝ) (a : Vec n) :
    ∫ w, Real.exp (θ * linW a w + μ * quadQ a w) ∂sample ν n =
      ∏ i, ∫ w, Real.exp ((θ * a i) * w + (μ * a i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) := by
  have e : (fun w : Vec n => Real.exp (θ * linW a w + μ * quadQ a w)) =
      fun w => ∏ i, Real.exp ((θ * a i) * w i + (μ * a i ^ 2) * (w i ^ 2 - 1)) := by
    funext w; unfold linW quadQ; rw [mul_sum, mul_sum, ← sum_add_distrib, Real.exp_sum]
    exact prod_congr rfl fun i _ => by ring_nf
  rw [e]
  let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
    (fun i w => Real.exp ((θ * a i) * w + (μ * a i ^ 2) * (w ^ 2 - 1))) ms
    (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))

theorem quad_mgf_integrable (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a : Vec n) :
    Integrable (fun w => Real.exp (θ * linW a w + μ * quadQ a w)) (sample ν n) := by
  by_contra h
  have := integral_undef h
  rw [quad_mgf_eq] at this
  have hp : 0 < ∏ i, ∫ w, Real.exp ((θ * a i) * w + (μ * a i ^ 2) * (w ^ 2 - 1))
      ∂(ν : Measure ℝ) :=
    prod_pos fun i _ => integral_exp_pos (row_quad_integrable weights _ _)
  exact hp.ne' this

/-- **Generating-function bound for `(Σ aᵢwᵢ, Q)`.** -/
theorem quad_mgf_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (θ μ : ℝ) (a : Vec n) (hτ : ∀ i, |θ * a i| * B ≤ 1)
    (hκ : ∀ i, |μ * a i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (θ * linW a w + μ * quadQ a w) ∂sample ν n ≤
      (∏ i, tiltNorm ν (θ * a i)) * Real.exp (μ ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4 +
        |μ| * |θ| * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |a i| ^ 3) := by
  rw [quad_mgf_eq]
  have step : ∀ i, ∫ w, Real.exp ((θ * a i) * w + (μ * a i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) ≤
      tiltNorm ν (θ * a i) * Real.exp ((μ * a i ^ 2) ^ 2 * (B ^ 2 + 1) ^ 2 +
        |μ * a i ^ 2| * |θ * a i| * (2 * Real.exp 1 * B * (B ^ 2 + 1))) :=
    fun i => row_quad_mgf weights hB (hτ i) (hκ i)
  refine (prod_le_prod (fun i _ => (integral_exp_pos (row_quad_integrable weights _ _)).le)
    fun i _ => step i).trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_mul, abs_pow, show |a i| ^ 3 = |a i| ^ 2 * |a i| by ring,
    show a i ^ 4 = (a i ^ 2) ^ 2 by ring, sq_abs]
  ring

/-- **Tail part of the strip**: `η < |Q| ≤ 1`, with the tilt kept so the bound is relative. -/
theorem strip_tail (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {θ lam t η : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (ht : 0 < t) :
    (sample ν n).real {w | |liftSum a (fun i => -t * a i ^ 2 / 2) w - t| ≤ t * quadQ a w ^ 2 / 2 ∧
        η < |quadQ a w| ∧ |quadQ a w| ≤ 1} ≤
      Real.exp (-(θ * t) - lam * η) *
        ((∫ w, Real.exp (θ * linW a w + (θ * t + lam) * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (θ * linW a w + (-(θ * t + lam)) * quadQ a w) ∂sample ν n) := by
  set r : Vec n := fun i => -t * a i ^ 2 / 2
  set E := {w : Vec n | |liftSum a r w - t| ≤ t * quadQ a w ^ 2 / 2 ∧
    η < |quadQ a w| ∧ |quadQ a w| ≤ 1}
  have hEm : MeasurableSet E := by
    have mX := liftSum_measurable a r
    have mQ := quadQ_measurable a
    have m1 : Measurable fun w => |liftSum a r w - t| := (mX.sub measurable_const).abs
    have m2 : Measurable fun w => t * quadQ a w ^ 2 / 2 := ((mQ.pow_const 2).const_mul t).div_const 2
    exact (measurableSet_le m1 m2).inter
      ((measurableSet_lt measurable_const mQ.abs).inter (measurableSet_le mQ.abs measurable_const))
  set μ := θ * t + lam
  set G : Vec n → ℝ := fun w => Real.exp (-(θ * t) - lam * η) *
    (Real.exp (θ * linW a w + μ * quadQ a w) + Real.exp (θ * linW a w + (-μ) * quadQ a w))
  have iG : Integrable G (sample ν n) :=
    ((quad_mgf_integrable ν weights θ μ a).add (quad_mgf_integrable ν weights θ (-μ) a)).const_mul _
  have hG0 : ∀ w, 0 ≤ G w := fun w => by positivity
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      obtain ⟨h1, h2, h3⟩ := hw
      have hL := linW_eq_lift a t w
      have a1 := (abs_le.mp h1).1
      have hq2 : quadQ a w ^ 2 ≤ |quadQ a w| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (quadQ a w)]
      have hqa : -|quadQ a w| ≤ quadQ a w := neg_abs_le _
      have lowL : t - t * |quadQ a w| ≤ linW a w := by
        rw [hL]; simp only [r] at a1
        nlinarith
      have key : 0 ≤ -(θ * t) - lam * η + (θ * linW a w + μ * |quadQ a w|) := by
        simp only [μ]
        have := mul_le_mul_of_nonneg_left lowL hθ
        have := mul_le_mul_of_nonneg_left h2.le hlam
        nlinarith
      have habs : Real.exp (θ * linW a w + μ * |quadQ a w|) ≤
          Real.exp (θ * linW a w + μ * quadQ a w) + Real.exp (θ * linW a w + (-μ) * quadQ a w) := by
        rcases abs_cases (quadQ a w) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos (θ * linW a w + (-μ) * quadQ a w)]
        · rw [h, show μ * -quadQ a w = (-μ) * quadQ a w by ring]
          linarith [Real.exp_pos (θ * linW a w + μ * quadQ a w)]
      calc (1 : ℝ) ≤ Real.exp (-(θ * t) - lam * η + (θ * linW a w + μ * |quadQ a w|)) :=
            Real.one_le_exp key
        _ = Real.exp (-(θ * t) - lam * η) * Real.exp (θ * linW a w + μ * |quadQ a w|) :=
            Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; exact hG0 w
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_mul_left, integral_add (quad_mgf_integrable ν weights θ μ a)
    (quad_mgf_integrable ν weights θ (-μ) a)]

/-- Far tail `|Q| > 1` (untilted, exponentially small). -/
theorem quad_far_tail (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (sample ν n).real {w | 1 < |quadQ a w|} ≤ Real.exp (-lam) *
      ((∫ w, Real.exp (0 * linW a w + lam * quadQ a w) ∂sample ν n) +
        ∫ w, Real.exp (0 * linW a w + (-lam) * quadQ a w) ∂sample ν n) := by
  set E := {w : Vec n | 1 < |quadQ a w|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (quadQ_measurable a).abs
  set G : Vec n → ℝ := fun w => Real.exp (-lam) *
    (Real.exp (0 * linW a w + lam * quadQ a w) + Real.exp (0 * linW a w + (-lam) * quadQ a w))
  have iG : Integrable G (sample ν n) :=
    ((quad_mgf_integrable ν weights 0 lam a).add
      (quad_mgf_integrable ν weights 0 (-lam) a)).const_mul _
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have hw' : 1 < |quadQ a w| := hw
      have habs : Real.exp (lam * |quadQ a w|) ≤
          Real.exp (0 * linW a w + lam * quadQ a w) +
            Real.exp (0 * linW a w + (-lam) * quadQ a w) := by
        simp only [zero_mul, zero_add]
        rcases abs_cases (quadQ a w) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos ((-lam) * quadQ a w)]
        · rw [h, show lam * -quadQ a w = (-lam) * quadQ a w by ring]
          linarith [Real.exp_pos (lam * quadQ a w)]
      have key : 0 ≤ -lam + lam * |quadQ a w| := by nlinarith
      calc (1 : ℝ) ≤ Real.exp (-lam + lam * |quadQ a w|) := Real.one_le_exp key
        _ = Real.exp (-lam) * Real.exp (lam * |quadQ a w|) := Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; simp only [G]; positivity
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_mul_left, integral_add (quad_mgf_integrable ν weights 0 lam a)
    (quad_mgf_integrable ν weights 0 (-lam) a)]

/-- **Relative strip bound for one column** (three parts: main, tail, far tail). -/
theorem strip_rel (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a : Vec n) (θ : ℝ) (hθ : 0 ≤ θ) {c u₁ T₀ Ξ t η lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (ht : 0 < t) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) :
    (sample ν n).real {w | |liftSum a (fun i => -t * a i ^ 2 / 2) w - t| ≤
        t * quadQ a w ^ 2 / 2} ≤
      (∏ i, tiltNorm ν (θ * a i)) * Real.exp (-(θ * (t - t * η / 2 - t * η ^ 2 / 2))) *
        (Real.exp (1 / 2) * (t * η ^ 2 / 2 / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) +
      Real.exp (-(θ * t) - lam * η) *
        ((∫ w, Real.exp (θ * linW a w + (θ * t + lam) * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (θ * linW a w + (-(θ * t + lam)) * quadQ a w) ∂sample ν n) +
      Real.exp (-lam') *
        ((∫ w, Real.exp (0 * linW a w + lam' * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (0 * linW a w + (-lam') * quadQ a w) ∂sample ν n) := by
  set r : Vec n := fun i => -t * a i ^ 2 / 2
  set E₁ := {w | |liftSum a r w - t| ≤ t * η ^ 2 / 2 ∧ |quadQ a w| ≤ η}
  set E₂ := {w | |liftSum a r w - t| ≤ t * quadQ a w ^ 2 / 2 ∧ η < |quadQ a w| ∧ |quadQ a w| ≤ 1}
  set E₃ := {w : Vec n | 1 < |quadQ a w|}
  have hsub : {w | |liftSum a r w - t| ≤ t * quadQ a w ^ 2 / 2} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    intro w hw
    by_cases h3 : 1 < |quadQ a w|
    · exact Or.inr h3
    · push_neg at h3
      by_cases h2 : η < |quadQ a w|
      · exact Or.inl (Or.inr ⟨hw, h2, h3⟩)
      · push_neg at h2
        refine Or.inl (Or.inl ⟨hw.trans ?_, h2⟩)
        have : quadQ a w ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have := mul_le_mul_of_nonneg_left this ht.le
        linarith
  have m := strip_main ν weights a θ hθ hc hu₁ ht hη hS hdampT hθa ha Is hI
  have tl := strip_tail ν weights a (η := η) hθ hlam ht
  have fr := quad_far_tail ν weights a hlam'
  calc _ ≤ (sample ν n).real ((E₁ ∪ E₂) ∪ E₃) := measureReal_mono hsub
    _ ≤ (sample ν n).real (E₁ ∪ E₂) + (sample ν n).real E₃ := measureReal_union_le _ _
    _ ≤ ((sample ν n).real E₁ + (sample ν n).real E₂) + (sample ν n).real E₃ :=
        add_le_add_right (measureReal_union_le _ _) _
    _ ≤ _ := add_le_add (add_le_add m tl) fr

/-- Unit lift coefficients of column `j`. -/
def colA {p : ℕ} (y : Rows n p) (j : Fin p) : Vec n :=
  fun i => dev y i j / Real.sqrt (∑ k, dev y k j ^ 2)

theorem colA_sq_sum {p : ℕ} (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2) :
    ∑ i, colA y j i ^ 2 = 1 := by
  simp only [colA, div_pow, ← Finset.sum_div]
  rw [Real.sq_sqrt hD.le]; exact div_self hD.ne'

/-- The strip of column `j` in lift coordinates. -/
theorem stripSet_eq {p : ℕ} (y : Rows n p) (s : ℝ) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev y i j ^ 2) :
    stripSet y s j = {w | |liftSum (colA y j) (fun i => -s * colA y j i ^ 2 / 2) w - s| ≤
      s * quadQ (colA y j) w ^ 2 / 2} := by
  ext w
  simp only [stripSet, Set.mem_setOf_eq]
  rw [show natScale y = fun k => Real.sqrt ((∑ i, dev y i k ^ 2) / n) from rfl]
  have hq : quadDev y (fun k => Real.sqrt ((∑ i, dev y i k ^ 2) / n)) w j = quadQ (colA y j) w := by
    rw [quadDev_natural y w j hn hD]
    unfold quadQ colA
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt hD.le]
  rw [lift_statistic_eq y w j hn hD s, hq]
  have hl : ∑ i, (dev y i j / Real.sqrt (∑ i, dev y i j ^ 2) * w i +
        (-s * dev y i j ^ 2 / (2 * ∑ i, dev y i j ^ 2)) * (w i ^ 2 - 1)) =
      liftSum (colA y j) (fun i => -s * colA y j i ^ 2 / 2) w := by
    unfold liftSum colA
    refine sum_congr rfl fun i _ => ?_
    simp only [div_pow, Real.sq_sqrt hD.le]
    field_simp
    ring
  rw [hl]

/-- **Explicit relative strip bound for column `j`.** With `a = colA y j`, `Z = Π M(θ aᵢ)`,
`μ = θ s + λ`, `A₁ = 2e B(B²+1)`, `A₂ = (B²+1)²`. -/
theorem stripSet_rel {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (j : Fin p) (hn : 0 < n) (hD : 0 < ∑ i, dev y i j ^ 2)
    (θ : ℝ) (hθ : 0 ≤ θ) {c u₁ T₀ Ξ η lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |θ * colA y j i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |colA y j i|)
    (hτB : ∀ i, |θ * colA y j i| * B ≤ 1)
    (hμB : ∀ i, |(θ * s + lam) * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1)
    (hlB : ∀ i, |lam' * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real (stripSet y s j) ≤
      (∏ i, tiltNorm ν (θ * colA y j i)) * Real.exp (-(θ * (s - s * η / 2 - s * η ^ 2 / 2))) *
        (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) +
      Real.exp (-(θ * s) - lam * η) * (2 * ((∏ i, tiltNorm ν (θ * colA y j i)) *
        Real.exp ((θ * s + lam) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4 +
          |θ * s + lam| * |θ| * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |colA y j i| ^ 3))) +
      Real.exp (-lam') * (2 * Real.exp (lam' ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4)) := by
  set a := colA y j
  have hS := colA_sq_sum y j hD
  rw [stripSet_eq y s j hn hD]
  have main := strip_rel ν weights a θ hθ (η := η) (lam := lam) (lam' := lam') hc hu₁ hs hη hη1
    hlam hlam' (by rw [hS]; exact one_pos) hdampT hθa ha Is hI
  rw [hS, mul_one] at main
  refine main.trans ?_
  have f1 := quad_mgf_le ν weights hB θ (θ * s + lam) a hτB hμB
  have f2 := quad_mgf_le ν weights hB θ (-(θ * s + lam)) a hτB (fun i => by
    rw [neg_mul, abs_neg]; exact hμB i)
  have f3 := quad_mgf_le ν weights hB 0 lam' a (fun i => by simp) hlB
  have f4 := quad_mgf_le ν weights hB 0 (-lam') a (fun i => by simp) (fun i => by
    rw [neg_mul, abs_neg]; exact hlB i)
  simp only [zero_mul, tiltNorm_zero, prod_const_one, one_mul, abs_zero, mul_zero, add_zero,
    neg_sq, abs_neg] at f1 f2 f3 f4
  simp only [zero_mul]
  have e1 := Real.exp_pos (-(θ * s) - lam * η)
  have e2 := Real.exp_pos (-lam')
  have k1 := mul_le_mul_of_nonneg_left (add_le_add f1 f2) e1.le
  have k2 := mul_le_mul_of_nonneg_left (add_le_add f3 f4) e2.le
  simp only [zero_mul, zero_add] at k2 ⊢
  linarith

theorem exp_third_le {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  norm_num at h
  have := (abs_le.mp h).2
  have h3 : 0 ≤ |x| ^ 3 := by positivity
  nlinarith

/-- **Tilt normalizer of a standardized bounded weight.** -/
theorem tiltNorm_le_gauss {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {τ : ℝ} (hτ : |τ| * B ≤ 1) :
    tiltNorm ν τ ≤ Real.exp (τ ^ 2 / 2 + |τ| ^ 3 * B ^ 3) := by
  have hsupp := weight_support weights
  have iW : Integrable (fun w : ℝ => w) (ν : Measure ℝ) :=
    (integrable_const B).mono' measurable_id.aestronglyMeasurable
      (hsupp.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw)
  have iW2 := sq_integrable_of_weights weights
  have iA := exp_tilt_integrable weights τ
  set K := |τ| ^ 3 * B ^ 3
  have hpt : ∀ᵐ w ∂(ν : Measure ℝ), Real.exp (τ * w) ≤ 1 + τ * w + τ ^ 2 / 2 * w ^ 2 + K := by
    filter_upwards [hsupp] with w hw
    have hx : |τ * w| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hτ
    have h := exp_third_le hx
    have h3 : |τ * w| ^ 3 ≤ K := by
      simp only [K]; rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity)
    nlinarith
  have iR : Integrable (fun w : ℝ => 1 + τ * w + τ ^ 2 / 2 * w ^ 2 + K) (ν : Measure ℝ) :=
    (((integrable_const 1).add (iW.const_mul τ)).add (iW2.const_mul _)).add (integrable_const K)
  have hint := integral_mono_ae iA iR hpt
  have hR : ∫ w : ℝ, (1 + τ * w + τ ^ 2 / 2 * w ^ 2 + K) ∂(ν : Measure ℝ) = 1 + τ ^ 2 / 2 + K := by
    rw [integral_add (f := fun w : ℝ => 1 + τ * w + τ ^ 2 / 2 * w ^ 2) (g := fun _ => K)
        (((integrable_const 1).add (iW.const_mul τ)).add (iW2.const_mul _)) (integrable_const K),
      integral_add (f := fun w : ℝ => 1 + τ * w) (g := fun w => τ ^ 2 / 2 * w ^ 2)
        ((integrable_const 1).add (iW.const_mul τ)) (iW2.const_mul _),
      integral_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun w => τ * w) (integrable_const 1)
        (iW.const_mul τ),
      integral_mul_left, integral_mul_left, weights.1, weights.2.1]
    simp
  rw [hR] at hint
  unfold tiltNorm
  refine hint.trans ?_
  have := Real.add_one_le_exp (τ ^ 2 / 2 + K)
  linarith

/-- **Normalizer of the column tilt.** -/
theorem tiltNorm_prod_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (θ : ℝ) (a : Vec n) (hτ : ∀ i, |θ * a i| * B ≤ 1) :
    ∏ i, tiltNorm ν (θ * a i) ≤
      Real.exp (θ ^ 2 / 2 * ∑ i, a i ^ 2 + |θ| ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3) := by
  refine (prod_le_prod (fun i _ => (tiltNorm_pos ν _ weights).le)
    fun i _ => tiltNorm_le_gauss weights hB (hτ i)).trans (le_of_eq ?_)
  rw [← Real.exp_sum, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul]; ring

/-- **Relative strip bound with the tilt at the level** (`θ = s`): the strip of column `j` costs
`e^{-s²/2}` times `Γ_j`, plus an exponentially small far tail. -/
theorem stripSet_gauss {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (j : Fin p) (hn : 0 < n) (hD : 0 < ∑ i, dev y i j ^ 2)
    {c u₁ T₀ Ξ η lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |s * colA y j i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |colA y j i|)
    (hτB : ∀ i, |s * colA y j i| * B ≤ 1)
    (hμB : ∀ i, |(s * s + lam) * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1)
    (hlB : ∀ i, |lam' * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real (stripSet y s j) ≤
      Real.exp (-(s ^ 2 / 2)) *
        (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * ∑ i, |colA y j i| ^ 3) *
            (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
              Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) +
          2 * Real.exp (-(lam * η) + (s * s + lam) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4 +
            (s * s + lam) * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |colA y j i| ^ 3 +
            s ^ 3 * B ^ 3 * ∑ i, |colA y j i| ^ 3)) +
      2 * Real.exp (-lam' + lam' ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4) := by
  have h := stripSet_rel ν weights hB y s j hn hD s hs.le (η := η) (lam := lam) (lam' := lam') hc hu₁
    hs hη hη1 hlam hlam' hdampT hθa ha Is hI hτB hμB hlB
  have hS := colA_sq_sum y j hD
  have hZ := tiltNorm_prod_le weights hB s (colA y j) hτB
  rw [hS, mul_one, abs_of_pos hs] at hZ
  have hμ : |s * s + lam| = s * s + lam := abs_of_nonneg (by positivity)
  rw [hμ, abs_of_pos hs] at h
  set Z := ∏ i, tiltNorm ν (s * colA y j i)
  set S3 := ∑ i, |colA y j i| ^ 3
  set S4 := ∑ i, colA y j i ^ 4
  set F := Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card)
  have hF : 0 ≤ F := by positivity
  set E1 := Real.exp ((s * s + lam) ^ 2 * (B ^ 2 + 1) ^ 2 * S4 +
    (s * s + lam) * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * S3)
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have t1 : Z * Real.exp (-(s * (s - s * η / 2 - s * η ^ 2 / 2))) * F ≤
      Real.exp (-(s ^ 2 / 2)) * (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * S3) * F) := by
    have ee : Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * S3) *
        Real.exp (-(s * (s - s * η / 2 - s * η ^ 2 / 2))) =
        Real.exp (-(s ^ 2 / 2)) * Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * S3) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Z * Real.exp (-(s * (s - s * η / 2 - s * η ^ 2 / 2))) * F ≤
        Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * S3) *
          Real.exp (-(s * (s - s * η / 2 - s * η ^ 2 / 2))) * F := by gcongr
      _ = _ := by rw [ee]; ring
  have t2 : Real.exp (-(s * s) - lam * η) * (2 * (Z * E1)) ≤
      Real.exp (-(s ^ 2 / 2)) * (2 * Real.exp (-(lam * η) + (s * s + lam) ^ 2 * (B ^ 2 + 1) ^ 2 * S4 +
        (s * s + lam) * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * S3 + s ^ 3 * B ^ 3 * S3)) := by
    calc Real.exp (-(s * s) - lam * η) * (2 * (Z * E1)) ≤
        Real.exp (-(s * s) - lam * η) * (2 * (Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * S3) * E1)) := by
          gcongr
      _ = _ := by
          have key : ∀ x y z u : ℝ, x + y + z = -(s ^ 2 / 2) + u →
              Real.exp x * (2 * (Real.exp y * Real.exp z)) =
                Real.exp (-(s ^ 2 / 2)) * (2 * Real.exp u) := by
            intro x y z u hxyz
            have : Real.exp x * Real.exp y * Real.exp z = Real.exp (-(s ^ 2 / 2)) * Real.exp u := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hxyz]
            linear_combination 2 * this
          exact key _ _ _ _ (by ring)
  have e3 : Real.exp (-lam') * (2 * Real.exp (lam' ^ 2 * (B ^ 2 + 1) ^ 2 * S4)) =
      2 * Real.exp (-lam' + lam' ^ 2 * (B ^ 2 + 1) ^ 2 * S4) := by
    rw [Real.exp_add]; ring
  rw [e3] at h
  linarith

/-- **The strip at the maximum level, summed over the retained coordinates.** -/
theorem stripMax_gauss {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    {c u₁ T₀ Ξ η lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ j ∈ S, ∀ i, |s * colA y j i| ≤ T₀) (ha : ∀ j ∈ S, ∀ i, Ξ ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (Is : Fin p → Finset (Fin n)) (hI : ∀ j ∈ S, ∀ i ∈ Is j, u₁ ≤ Ξ * |colA y j i|)
    (hτB : ∀ j ∈ S, ∀ i, |s * colA y j i| * B ≤ 1)
    (hμB : ∀ j ∈ S, ∀ i, |(s * s + lam) * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1)
    (hlB : ∀ j ∈ S, ∀ i, |lam' * colA y j i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    stripMax ν y s S ≤ ∑ j ∈ S,
      (Real.exp (-(s ^ 2 / 2)) *
        (Real.exp (s ^ 2 * (η / 2 + η ^ 2 / 2) + s ^ 3 * B ^ 3 * ∑ i, |colA y j i| ^ 3) *
            (Real.exp (1 / 2) * (s * η ^ 2 / 2 / Real.sqrt (2 * c) +
              Real.exp (-(c * u₁ ^ 2)) ^ (Is j).card)) +
          2 * Real.exp (-(lam * η) + (s * s + lam) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4 +
            (s * s + lam) * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |colA y j i| ^ 3 +
            s ^ 3 * B ^ 3 * ∑ i, |colA y j i| ^ 3)) +
      2 * Real.exp (-lam' + lam' ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, colA y j i ^ 4)) :=
  sum_le_sum fun j hj => stripSet_gauss ν weights hB y s j hn (hD j) hc hu₁ hs hη hη1 hlam hlam'
    hdampT (hθa j hj) (ha j hj) (Is j) (hI j hj) (hτB j hj) (hμB j hj) (hlB j hj)

end Section811
end OrdinaryWildThreeHalves
