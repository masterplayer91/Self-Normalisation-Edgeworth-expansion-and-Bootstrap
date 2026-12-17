/-
  (W4) route, step 4: split tilts. The multipliers are tilted linearly by `θ aᵢ wᵢ` on every row
  and quadratically by `μ bᵢ²(wᵢ² - 1)`; on the rows `J` where `b` vanishes the characteristic
  function of the lifted statistic keeps its damping, so the lifted statistic stays concentrated
  under the split tilt whatever happens on the other rows.
-/
import SelfNormalized.Section814W4Strip

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- Linear tilt by `a`, quadratic tilt by `b`. -/
def splitTilt (θ μ : ℝ) (a b : Vec n) (w : Vec n) : ℝ := θ * linW a w + μ * quadQ b w

theorem splitTilt_measurable (θ μ : ℝ) (a b : Vec n) : Measurable (splitTilt θ μ a b) := by
  have := linW_measurable a; have := quadQ_measurable b; unfold splitTilt; fun_prop

theorem splitTilt_integral (ν : ProbabilityMeasure ℝ) (θ μ : ℝ) (a b : Vec n) :
    ∫ w, Real.exp (splitTilt θ μ a b w) ∂sample ν n =
      ∏ i, ∫ w, Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) := by
  have e : (fun w : Vec n => Real.exp (splitTilt θ μ a b w)) =
      fun w => ∏ i, Real.exp ((θ * a i) * w i + (μ * b i ^ 2) * (w i ^ 2 - 1)) := by
    funext w; unfold splitTilt linW quadQ
    rw [mul_sum, mul_sum, ← sum_add_distrib, Real.exp_sum]
    exact prod_congr rfl fun i _ => by ring_nf
  rw [e]
  let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ)
    (fun i w => Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1))) ms
    (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))

theorem splitTilt_norm_pos (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b : Vec n) : 0 < ∫ w, Real.exp (splitTilt θ μ a b w) ∂sample ν n := by
  rw [splitTilt_integral]
  exact prod_pos fun i _ => integral_exp_pos (row_quad_integrable weights _ _)

theorem splitTilt_integrable (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b : Vec n) :
    Integrable (fun w => Real.exp (splitTilt θ μ a b w)) (sample ν n) := by
  by_contra h
  exact (splitTilt_norm_pos ν weights θ μ a b).ne' (integral_undef h)

/-- The tilted mean of `Q_b` under the linear tilt `θ a`. -/
def quadMean2 (ν : ProbabilityMeasure ℝ) (θ : ℝ) (a b : Vec n) : ℝ :=
  ∑ i, b i ^ 2 * tiltMean ν (θ * a i)

/-- **Centred split generating function.** -/
theorem splitTilt_centered (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b : Vec n) (hκ : ∀ i, |μ * b i ^ 2| * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (splitTilt θ μ a b w) ∂sample ν n ≤
      (∏ i, tiltNorm ν (θ * a i)) *
        Real.exp (μ * quadMean2 ν θ a b + μ ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) := by
  rw [splitTilt_integral]
  have step : ∀ i, ∫ w, Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) ≤
      tiltNorm ν (θ * a i) * Real.exp ((μ * b i ^ 2) * tiltMean ν (θ * a i) +
        (μ * b i ^ 2) ^ 2 * (B ^ 2 + 1) ^ 2) :=
    fun i => row_quad_mgf_centered weights (hκ i)
  refine (prod_le_prod (fun i _ => (integral_exp_pos (row_quad_integrable weights _ _)).le)
    fun i _ => step i).trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum]
  congr 2
  unfold quadMean2
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **Characteristic function under a split tilt.** Rows outside the support of `b` keep their
linearly tilted characteristic functions; the other rows are bounded trivially. -/
theorem splitTilt_charFun_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b r : Vec n) (J : Finset (Fin n)) (hJ : ∀ i ∈ J, b i = 0) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (splitTilt θ μ a b)‖ ≤
      ∏ i ∈ J, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ / tiltNorm ν (θ * a i) := by
  set N : Fin n → ℝ := fun i =>
    ∫ w, Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ) with hNdef
  set G : Fin n → ℝ → ℂ := fun i w =>
    (Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) : ℂ) *
      Complex.exp (((ξ * (a i * w + r i * (w ^ 2 - 1)) : ℝ) : ℂ) * I) with hGdef
  have hN : ∀ i, 0 < N i := fun i => integral_exp_pos (row_quad_integrable weights _ _)
  have hNp : 0 < ∏ i, N i := prod_pos fun i _ => hN i
  have hprod : ∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (splitTilt θ μ a b) =
      ((∏ i, N i)⁻¹ : ℝ) * ∏ i, ∫ w, G i w ∂(ν : Measure ℝ) := by
    rw [integral_tilted, splitTilt_integral]
    have e : ∀ w : Vec n, (Real.exp (splitTilt θ μ a b w) / ∏ i, N i) •
        Complex.exp (ξ * liftSum a r w * I) = ((∏ i, N i)⁻¹ : ℝ) * ∏ i, G i (w i) := fun w => by
      have h1 : splitTilt θ μ a b w =
          ∑ i, ((θ * a i) * w i + (μ * b i ^ 2) * (w i ^ 2 - 1)) := by
        unfold splitTilt linW quadQ
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      have h2 : (ξ : ℂ) * (liftSum a r w : ℂ) * I =
          ∑ i, (((ξ * (a i * w i + r i * (w i ^ 2 - 1)) : ℝ) : ℂ) * I) := by
        rw [← sum_mul]; unfold liftSum; push_cast; rw [mul_sum]
      rw [h1, h2, Complex.exp_sum, Real.exp_sum, Complex.real_smul]
      simp only [hGdef, prod_mul_distrib]
      push_cast
      ring
    rw [show (∏ i, ∫ w, Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) ∂(ν : Measure ℝ))
      = ∏ i, N i from rfl]
    simp_rw [e]
    rw [integral_const_mul]
    congr 1
    let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun _ => ⟨(ν : Measure ℝ)⟩
    exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ) G ms
      (fun _ => inferInstanceAs (SigmaFinite (ν : Measure ℝ)))
  rw [hprod, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp),
    norm_prod]
  have hGn : ∀ i w, ‖G i w‖ = Real.exp ((θ * a i) * w + (μ * b i ^ 2) * (w ^ 2 - 1)) :=
    fun i w => by
      simp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  have hbound : ∀ i, ‖∫ w, G i w ∂(ν : Measure ℝ)‖ ≤
      N i * (if i ∈ J then ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ / tiltNorm ν (θ * a i)
        else 1) := fun i => by
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      have hb := hJ i hi
      have hNi : N i = tiltNorm ν (θ * a i) := by
        simp only [N, hb]; unfold tiltNorm; congr 1; funext w; congr 1; ring
      have hGi : (fun w => G i w) = fun w => Complex.exp (((-(ξ * r i)) : ℝ) * I) *
          ((Real.exp ((θ * a i) * w) : ℂ) *
            Complex.exp ((qPhase (ξ * a i) (ξ * r i) w : ℂ) * I)) := by
        funext w
        simp only [G, hb]
        unfold qPhase
        rw [mul_left_comm, ← Complex.exp_add]
        congr 1
        · congr 1; ring
        · congr 1; push_cast; ring
      rw [hGi, integral_mul_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hNi]
      unfold quadCF
      rw [mul_div_cancel₀ _ (tiltNorm_pos ν _ weights).ne']
    · rw [if_neg hi, mul_one]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [hGn, N]
  have hP : ∏ i, ‖∫ w, G i w ∂(ν : Measure ℝ)‖ ≤ (∏ i, N i) *
      ∏ i ∈ J, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ / tiltNorm ν (θ * a i) := by
    have e := (prod_ite_mem univ J (fun i => ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ /
      tiltNorm ν (θ * a i)))
    rw [univ_inter] at e
    rw [← e, ← prod_mul_distrib]
    exact prod_le_prod (fun i _ => norm_nonneg _) fun i _ => by
      have := hbound i
      by_cases hi : i ∈ J
      · simpa [hi] using this
      · simpa [hi] using this
  rw [inv_mul_le_iff₀ hNp]
  exact hP

theorem split_profile (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b r : Vec n) (J : Finset (Fin n)) (hJ : ∀ i ∈ J, b i = 0)
    {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hIs : Is ⊆ J) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (splitTilt θ μ a b)‖ ≤
      if |ξ| ≤ Ξ then Real.exp (-(c * (∑ i ∈ J, a i ^ 2) * ξ ^ 2))
      else Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
  refine (splitTilt_charFun_le ν weights θ μ a b r J hJ ξ).trans ?_
  have red : ∏ i ∈ J, ‖quadCF ν (θ * a i) (ξ * a i) (ξ * r i)‖ / tiltNorm ν (θ * a i) ≤
      ∏ i ∈ J, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) :=
    prod_le_prod (fun i _ => div_nonneg (norm_nonneg _) (tiltNorm_pos ν (θ * a i) weights).le)
      fun i _ => by
        have h1 := hdampT (θ * a i) (hθ i) (ξ * a i) (ξ * r i)
        have h2 := tiltNorm_pos ν (θ * a i) weights
        rw [div_le_iff₀ h2]
        linarith only [h1, mul_comm (tiltNorm ν (θ * a i))
          (Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))))]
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
    rw [← prod_sdiff hIs]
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
    have h2 : ∏ i ∈ J \ Is, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) ≤ 1 :=
      prod_le_one (fun i _ => (Real.exp_pos _).le) fun i _ => by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hc.le (le_min (sq_nonneg _) (sq_nonneg _))
    calc _ ≤ 1 * Real.exp (-(c * u₁ ^ 2)) ^ Is.card :=
          mul_le_mul h2 h1 (prod_nonneg fun i _ => (Real.exp_pos _).le) zero_le_one
      _ = _ := one_mul _

/-- **Concentration under a split tilt**, from the damping on the rows `J` alone. -/
theorem split_concentration (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ μ : ℝ) (a b r : Vec n) (J : Finset (Fin n)) (hJ : ∀ i ∈ J, b i = 0)
    {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁) (hS : 0 < ∑ i ∈ J, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hIs : Is ⊆ J) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) :
    haveI := isProbabilityMeasure_tilted (splitTilt_integrable ν weights θ μ a b)
    ((sample ν n).tilted (splitTilt θ μ a b)).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (2 * (c * ∑ i ∈ J, a i ^ 2)) +
        Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
  haveI := isProbabilityMeasure_tilted (splitTilt_integrable ν weights θ μ a b)
  have hρ0 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) := (Real.exp_pos _).le
  set S := ∑ i ∈ J, a i ^ 2
  set b' := c * S
  have hb : 0 < b' := mul_pos hc hS
  set g : ℝ → ℝ := fun ξ => if |ξ| ≤ Ξ then Real.exp (-(b' * ξ ^ 2))
    else Real.exp (-(c * u₁ ^ 2)) ^ Is.card
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have gm : Measurable g := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  have gle : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-b' * ξ ^ 2) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card *
        Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have p1 := Real.exp_pos (-(κ ^ 2 / 2) * ξ ^ 2)
    have p2 := Real.exp_pos (-b' * ξ ^ 2)
    have p3 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) ^ Is.card := pow_nonneg hρ0 _
    simp only [g]
    split_ifs
    · have : Real.exp (-(b' * ξ ^ 2)) = Real.exp (-b' * ξ ^ 2) := by ring_nf
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
    · nlinarith
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; split_ifs <;> positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-b' * ξ ^ 2) +
      Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' (gm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact gle ξ)
  have main := gauss_concentration_of_bound ((sample ν n).tilted (splitTilt θ μ a b))
    (liftSum_measurable a r) hκ t gint
    (fun ξ => split_profile ν weights θ μ a b r J hJ hc hu₁ hdampT hθ ha Is hIs hI ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / b') + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum gle).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / b') + Real.exp (-(c * u₁ ^ 2)) ^ Is.card *
            Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / b') / Real.sqrt (π / (κ ^ 2 / 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / b' / (π / (κ ^ 2 / 2)) = κ ^ 2 / (2 * b') := by
            field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

theorem indicator_exp_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (A : Set Ω) (hA : MeasurableSet A) (hpos : 0 < ∫ w, Real.exp (f w) ∂P) :
    ∫ w, A.indicator (fun w => Real.exp (f w)) w ∂P =
      (∫ w, Real.exp (f w) ∂P) * (P.tilted f).real A := by
  have h := setIntegral_tilted' (μ := P) f (fun _ => (1:ℝ)) hA
  rw [integral_indicator hA]
  simp only [smul_eq_mul, mul_one, setIntegral_const] at h
  rw [integral_div] at h
  rw [h]; field_simp

/-- The six-term algebra behind the weighted second moment. -/
theorem six_sum_le {Z m A ε κ : ℝ} (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    4 / ε ^ 2 * Real.exp (-(ε * m)) * (Z * Real.exp ((ε + κ) * m + (ε + κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (-(ε * m)) * (Z * Real.exp ((ε - κ) * m + (ε - κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (ε * m) * (Z * Real.exp ((-ε + κ) * m + (-ε + κ) ^ 2 * A)) +
        4 / ε ^ 2 * Real.exp (ε * m) * (Z * Real.exp ((-ε - κ) * m + (-ε - κ) ^ 2 * A)) +
        2 * m ^ 2 * (Z * Real.exp (κ * m + κ ^ 2 * A)) +
        2 * m ^ 2 * (Z * Real.exp (-κ * m + (-κ) ^ 2 * A)) ≤
      Z * (Real.exp (κ * m) + Real.exp (-(κ * m))) *
        (8 / ε ^ 2 * Real.exp ((ε + κ) ^ 2 * A) + 2 * m ^ 2 * Real.exp (κ ^ 2 * A)) := by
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
  have x5 : Real.exp (κ * m + κ ^ 2 * A) = Real.exp (κ * m) * Real.exp (κ ^ 2 * A) :=
    Real.exp_add _ _
  have x6 : Real.exp (-κ * m + (-κ) ^ 2 * A) = Real.exp (-(κ * m)) * Real.exp (κ ^ 2 * A) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc4 : 0 ≤ 4 / ε ^ 2 := by positivity
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 hZ) hc4
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x3 hZ) hc4
  calc _ = 4 / ε ^ 2 * (Z * (Real.exp (-(ε * m)) * Real.exp ((ε + κ) * m + (ε + κ) ^ 2 * A))) +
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

/-- **Weighted second moment of `Q_b` on an event.** If every split tilt with `|μ| ≤ ε + κ`
gives the event `A` probability at most `C`, then
`E[e^{θ L_a} Q_b² e^{κ|Q_b|}; A] ≤ C Z_θ (e^{κm} + e^{-κm}) (8/ε² e^{(ε+κ)²A_b} + 2m² e^{κ²A_b})`. -/
theorem split_sq_exp_set_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ : ℝ) (a b : Vec n) {ε κ C : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hrow : ∀ i, (ε + κ) * b i ^ 2 * (B ^ 2 + 1) ≤ 1) (A : Set (Vec n)) (hA : MeasurableSet A)
    (hPA : ∀ μ, |μ| ≤ ε + κ → ((sample ν n).tilted (splitTilt θ μ a b)).real A ≤ C) :
    ∫ w, A.indicator (fun w => Real.exp (θ * linW a w) *
        (quadQ b w ^ 2 * Real.exp (κ * |quadQ b w|))) w ∂sample ν n ≤
      C * ((∏ i, tiltNorm ν (θ * a i)) *
        (Real.exp (κ * quadMean2 ν θ a b) + Real.exp (-(κ * quadMean2 ν θ a b))) *
        (8 / ε ^ 2 * Real.exp ((ε + κ) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) +
          2 * quadMean2 ν θ a b ^ 2 * Real.exp (κ ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)))) := by
  set m := quadMean2 ν θ a b
  set Ab := (B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4
  set Z := ∏ i, tiltNorm ν (θ * a i)
  have hZ : 0 < Z := tiltNorm_prod_pos ν weights θ a
  have hAb : 0 ≤ Ab := by positivity
  set G : ℝ → Vec n → ℝ := fun μ w => Real.exp (splitTilt θ μ a b w)
  have hG : ∀ μ, |μ| ≤ ε + κ → ∫ w, A.indicator (G μ) w ∂sample ν n ≤
      C * (Z * Real.exp (μ * m + μ ^ 2 * Ab)) := fun μ hμ => by
    have h1 := splitTilt_centered ν weights θ μ a b (fun i => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (b i))]
      calc |μ| * b i ^ 2 * (B ^ 2 + 1) ≤ (ε + κ) * b i ^ 2 * (B ^ 2 + 1) := by gcongr
        _ ≤ 1 := hrow i)
    have h2 := indicator_exp_integral (sample ν n) (splitTilt θ μ a b) A hA
      (splitTilt_norm_pos ν weights θ μ a b)
    simp only [G]
    rw [h2]
    have h3 := hPA μ hμ
    have h4 : 0 ≤ ((sample ν n).tilted (splitTilt θ μ a b)).real A := measureReal_nonneg
    have h5 := (splitTilt_norm_pos ν weights θ μ a b).le
    calc _ ≤ (Z * Real.exp (μ * m + μ ^ 2 * Ab)) * C := mul_le_mul h1 h3 h4 (by positivity)
      _ = _ := mul_comm _ _
  have iG : ∀ μ, Integrable (A.indicator (G μ)) (sample ν n) := fun μ =>
    (splitTilt_integrable ν weights θ μ a b).indicator hA
  set ν6 : Fin 6 → ℝ := ![ε + κ, ε - κ, -ε + κ, -ε - κ, κ, -κ]
  set c6 : Fin 6 → ℝ := ![4 / ε ^ 2 * Real.exp (-(ε * m)), 4 / ε ^ 2 * Real.exp (-(ε * m)),
    4 / ε ^ 2 * Real.exp (ε * m), 4 / ε ^ 2 * Real.exp (ε * m), 2 * m ^ 2, 2 * m ^ 2]
  have hc : ∀ k, 0 ≤ c6 k := fun k => by
    fin_cases k <;> simp [c6] <;> positivity
  have hb : ∀ k, |ν6 k| ≤ ε + κ := fun k => by
    fin_cases k <;> simp [ν6] <;> (rw [abs_le]; constructor <;> linarith)
  have hpt : ∀ w, A.indicator (fun w => Real.exp (θ * linW a w) *
      (quadQ b w ^ 2 * Real.exp (κ * |quadQ b w|))) w ≤
      ∑ k, c6 k * A.indicator (G (ν6 k)) w := fun w => by
    by_cases hw : w ∈ A
    · simp only [Set.indicator_of_mem hw]
      have h := sq_exp_abs_le (quadQ b w) m ε κ hε hκ
      have hL := Real.exp_pos (θ * linW a w)
      have := mul_le_mul_of_nonneg_left h hL.le
      refine this.trans (le_of_eq ?_)
      simp only [Fin.sum_univ_six, ν6, c6, G, splitTilt, Matrix.cons_val, Matrix.cons_val_zero,
        Real.exp_add]
      ring
    · simp only [Set.indicator_of_not_mem hw, mul_zero, sum_const_zero, le_refl]
  have iS : Integrable (fun w => ∑ k, c6 k * A.indicator (G (ν6 k)) w) (sample ν n) :=
    integrable_finset_sum (Finset.univ : Finset (Fin 6)) fun k _ => (iG (ν6 k)).const_mul (c6 k)
  have iL : Integrable (A.indicator (fun w => Real.exp (θ * linW a w) *
      (quadQ b w ^ 2 * Real.exp (κ * |quadQ b w|)))) (sample ν n) := by
    refine iS.mono' ?_ ?_
    · have := quadQ_measurable b; have := linW_measurable a
      exact (Measurable.indicator (by fun_prop) hA).aestronglyMeasurable
    · exact ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun w _ => by positivity) w)]
        exact hpt w
  refine (integral_mono iL iS hpt).trans ?_
  rw [integral_finset_sum _ fun k _ => (iG (ν6 k)).const_mul (c6 k)]
  simp only [integral_const_mul]
  have step : ∀ k, c6 k * ∫ w, A.indicator (G (ν6 k)) w ∂sample ν n ≤
      C * (c6 k * (Z * Real.exp (ν6 k * m + ν6 k ^ 2 * Ab))) := fun k => by
    have := mul_le_mul_of_nonneg_left (hG _ (hb k)) (hc k)
    linarith only [this, mul_left_comm (c6 k) C (Z * Real.exp (ν6 k * m + ν6 k ^ 2 * Ab))]
  refine (sum_le_sum fun k _ => step k).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  simp only [Fin.sum_univ_six, ν6, c6, Matrix.cons_val, Matrix.cons_val_zero]
  exact six_sum_le hZ.le hAb hε hκ

end Section811
end OrdinaryWildThreeHalves
