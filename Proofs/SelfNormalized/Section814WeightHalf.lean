/-
  Half-sample conditioning over the bootstrap weights (GAP 5 fix, part 1).
  * the tilted weight sample is the product of the tilted marginals (`pi_tilted`);
  * merging two independent copies on a coordinate set `I` reproduces a product law (`pi_merge`);
  * crossing bound with a width that depends on one half only (`pi_half_crossing`);
  * concentration of a lifted statistic under a tilt by an arbitrary vector `b`
    (`tilted_lift_concentrationB`), so that the statistic may use only one half of the rows.
-/
import SelfNormalized.Section814TiltStrip
import SelfNormalized.Section813SampleTilt
import SelfNormalized.Section813Witness

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- **The tilted product is the product of the tilted marginals.** -/
theorem pi_tilted {m : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P] (g : Fin m → ℝ → ℝ)
    (gi : ∀ i, Integrable (fun y => Real.exp (g i y)) P) :
    (Measure.pi fun _ : Fin m => P).tilted (fun x => ∑ i, g i (x i)) =
      Measure.pi fun i => P.tilted (g i) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [tilted_apply_eq_ofReal_integral' _ hbox]
  simp_rw [tilted_apply_eq_ofReal_integral' _ (hs _)]
  set Z : Fin m → ℝ := fun i => ∫ y, Real.exp (g i y) ∂P
  have hZ : ∀ i, 0 < Z i := fun i => integral_exp_pos (gi i)
  have hZt : ∫ x, Real.exp (∑ i, g i (x i)) ∂Measure.pi (fun _ : Fin m => P) = ∏ i, Z i := by
    simp_rw [Real.exp_sum]
    exact Section813.pi_prod_integral_gen P (fun i y => Real.exp (g i y))
  rw [hZt]
  have hfac : ∀ i, 0 ≤ ∫ y in s i, Real.exp (g i y) / Z i ∂P :=
    fun i => setIntegral_nonneg (hs i) fun y _ => (div_pos (Real.exp_pos _) (hZ i)).le
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hfac i)]
  congr 1
  rw [← integral_indicator hbox]
  have hpt : (Set.univ.pi s).indicator (fun x => Real.exp (∑ i, g i (x i)) / ∏ i, Z i) =
      fun x => ∏ i, (s i).indicator (fun y => Real.exp (g i y) / Z i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      have hx' : ∀ i, x i ∈ s i := fun i => hx i (Set.mem_univ i)
      simp_rw [Set.indicator_of_mem (hx' _)]
      rw [Real.exp_sum, Finset.prod_div_distrib]
    · rw [Set.indicator_of_not_mem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  rw [hpt, Section813.pi_prod_integral_gen P]
  exact Finset.prod_congr rfl fun i _ => integral_indicator (hs i)

/-- Merging two weight vectors on a coordinate set. -/
def mergeI (I : Finset (Fin n)) (u v : Vec n) : Vec n := fun i => if i ∈ I then u i else v i

theorem mergeI_measurable (I : Finset (Fin n)) :
    Measurable (fun q : Vec n × Vec n => mergeI I q.1 q.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold mergeI
  by_cases h : i ∈ I
  · simp only [h, if_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [h, if_false]; exact (measurable_pi_apply i).comp measurable_snd

/-- **Merging two independent copies of a product law gives the product law.** -/
theorem pi_merge (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] (I : Finset (Fin n)) :
    ((Measure.pi m).prod (Measure.pi m)).map (fun q => mergeI I q.1 q.2) = Measure.pi m := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (mergeI_measurable I) (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : Vec n × Vec n => mergeI I q.1 q.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ I then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ I then Set.univ else s i) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, mergeI]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ I
        · have := h i; simp only [hi, if_true] at this ⊢; exact this
        · simp only [hi, if_false]; exact Set.mem_univ _
      · by_cases hi : i ∈ I
        · simp only [hi, if_true]; exact Set.mem_univ _
        · have := h i; simp only [hi, if_false] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ I
      · have := h1 i; simp only [hi, if_true] at this ⊢; exact this
      · have := h2 i; simp only [hi, if_false] at this ⊢; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp only [hi, if_true, measure_univ, mul_one]
  · simp only [hi, if_false, measure_univ, one_mul]

/-- **Half-sample crossing for a product law.** The width depends only on the coordinates in
`I`, the statistic splits as `X₁ + X₂` with `X₂` depending only on the other coordinates. -/
theorem pi_half_crossing (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (I : Finset (Fin n)) (X₁ X₂ W : Vec n → ℝ) (m₁ : Measurable X₁) (m₂ : Measurable X₂)
    (mW : Measurable W) (hX₁ : ∀ u v, X₁ (mergeI I u v) = X₁ u)
    (hX₂ : ∀ u v, X₂ (mergeI I u v) = X₂ v) (hW : ∀ u v, W (mergeI I u v) = W u)
    (hW0 : ∀ w, 0 ≤ W w) (Wi : Integrable W (Measure.pi m)) {K ξ : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hcond : ∀ c δ, 0 ≤ δ → (Measure.pi m).real {w | |X₂ w - c| ≤ δ} ≤ K * δ + ξ) (s : ℝ) :
    (Measure.pi m).real {w | |X₁ w + X₂ w - s| ≤ W w} ≤ K * (∫ w, W w ∂Measure.pi m) + ξ := by
  have hE : MeasurableSet {w : Vec n | |X₁ w + X₂ w - s| ≤ W w} :=
    measurableSet_le (((m₁.add m₂).sub measurable_const).abs) mW
  have key : (Measure.pi m).real {w | |X₁ w + X₂ w - s| ≤ W w} =
      ((Measure.pi m).prod (Measure.pi m)).real
        {q : Vec n × Vec n | |(X₁ q.1 + X₂ q.2) - s| ≤ W q.1} := by
    conv_lhs => rw [← pi_merge m I]
    rw [measureReal_def, Measure.map_apply (mergeI_measurable I) hE, measureReal_def]
    congr 2
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hX₁, hX₂, hW]
  rw [key]
  refine half_crossing (Measure.pi m) (Measure.pi m) (fun a b => X₁ a + X₂ b) ?_ W mW hW0 Wi hK hξ
    ?_
  · exact (m₁.comp measurable_fst).add (m₂.comp measurable_snd)
  · intro a δ hδ
    have := hcond (s - X₁ a) δ hδ
    refine le_trans (le_of_eq ?_) this
    congr 1; ext b; simp only [Set.mem_setOf_eq]
    rw [show X₁ a + X₂ b - s = X₂ b - (s - X₁ a) by ring]

/-! ### Concentration of a lifted statistic under a tilt by an arbitrary vector -/

theorem exp_linW_integral1 (ν : ProbabilityMeasure ℝ) (b : Vec n) :
    ∫ w, Real.exp (linW b w) ∂sample ν n = ∏ i, tiltNorm ν (b i) := by
  simpa using exp_linW_integral ν 1 b

theorem exp_linW_integrable1 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (b : Vec n) : Integrable (fun w => Real.exp (linW b w)) (sample ν n) := by
  simpa using exp_linW_integrable ν weights 1 b

theorem tilted_lift_charFunB (ν : ProbabilityMeasure ℝ) (b a r : Vec n) (ξ : ℝ) :
    ∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (fun w => linW b w) =
      ((∏ i, tiltNorm ν (b i))⁻¹ : ℝ) *
        (Complex.exp (((-(ξ * ∑ i, r i) : ℝ) : ℂ) * I) *
          ∏ i, quadCF ν (b i) (ξ * a i) (ξ * r i)) := by
  rw [integral_tilted, exp_linW_integral1]
  have h := liftedTransform_eq_prod ν (fun i => b i) (fun i => ξ * a i) (fun i => ξ * r i)
  rw [← h, liftedTransform_eq_exp, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext w
  rw [Complex.real_smul]
  have e1 : Real.exp (linW b w) = Real.exp (∑ i, b i * w i) := rfl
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

/-- At frequencies beyond the cutoff, every row contributes at least the
damping it had at the cutoff. Summing this energy avoids a requirement that
several distinct rows attain the same maximal absolute coefficient. -/
theorem tilted_lift_profileB (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (b a r : Vec n) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |b i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : (Is.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, a i ^ 2) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * I) ∂(sample ν n).tilted (fun w => linW b w)‖ ≤
      if |ξ| ≤ |Ξ| then Real.exp (-(c * (∑ i, a i ^ 2) * ξ ^ 2))
      else Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
  have hZ := (prod_pos fun i _ => tiltNorm_pos ν (b i) weights : 0 < ∏ i, tiltNorm ν (b i))
  have hz : ∀ i, 0 < tiltNorm ν (b i) := fun i => tiltNorm_pos ν _ weights
  rw [tilted_lift_charFunB, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ), norm_prod]
  have step : ∀ i, ‖quadCF ν (b i) (ξ * a i) (ξ * r i)‖ ≤
      tiltNorm ν (b i) * Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) :=
    fun i => hdampT _ (hθ i) _ _
  have hprod : ∏ i, ‖quadCF ν (b i) (ξ * a i) (ξ * r i)‖ ≤
      (∏ i, tiltNorm ν (b i)) * ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => norm_nonneg _) fun i _ => step i
  have red : (∏ i, tiltNorm ν (b i))⁻¹ * ∏ i, ‖quadCF ν (b i) (ξ * a i) (ξ * r i)‖ ≤
      ∏ i, Real.exp (-(c * min ((ξ * a i) ^ 2) (u₁ ^ 2))) := by
    rw [inv_mul_le_iff₀ hZ]; exact hprod
  refine red.trans ?_
  split_ifs with hξ
  · rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have : ∀ i, (ξ * a i) ^ 2 ≤ u₁ ^ 2 := fun i => by
      have : ξ ^ 2 ≤ Ξ ^ 2 := by
        rw [← sq_abs ξ, ← sq_abs Ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
      calc (ξ * a i) ^ 2 = ξ ^ 2 * a i ^ 2 := by ring
        _ ≤ Ξ ^ 2 * a i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ _ := ha i
    rw [le_neg, ← sum_neg_distrib]
    simp only [neg_neg, min_eq_left (this _)]
    rw [mul_sum, sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  · push_neg at hξ
    have hfreq : Ξ ^ 2 ≤ ξ ^ 2 := by
      rw [← sq_abs Ξ, ← sq_abs ξ]
      exact pow_le_pow_left₀ (abs_nonneg _) hξ.le 2
    have hsum : (Is.card : ℝ) * u₁ ^ 2 ≤ ∑ i, min ((ξ * a i) ^ 2) (u₁ ^ 2) := by
      refine hI.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => le_min ?_ (ha i)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hfreq (sq_nonneg _)
    rw [← Real.exp_sum, ← Real.exp_nat_mul, Real.exp_le_exp, sum_neg_distrib, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hsum hc.le
    linarith

theorem tilted_lift_concentrationB (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (b a r : Vec n) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |b i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : (Is.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, a i ^ 2) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable1 ν weights b)
    ((sample ν n).tilted (fun w => linW b w)).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable1 ν weights b)
  have hρ0 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) := (Real.exp_pos _).le
  set S := ∑ i, a i ^ 2
  set bb := c * S
  have hb : 0 < bb := mul_pos hc hS
  set g : ℝ → ℝ := fun ξ => if |ξ| ≤ |Ξ| then Real.exp (-(bb * ξ ^ 2)) else Real.exp (-(c * u₁ ^ 2)) ^ Is.card
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have gm : Measurable g := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  have gle : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-bb * ξ ^ 2) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have p1 := Real.exp_pos (-(κ ^ 2 / 2) * ξ ^ 2)
    have p2 := Real.exp_pos (-bb * ξ ^ 2)
    have p3 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) ^ Is.card := pow_nonneg hρ0 _
    simp only [g]
    split_ifs
    · have : Real.exp (-(bb * ξ ^ 2)) = Real.exp (-bb * ξ ^ 2) := by ring_nf
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
    · nlinarith
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; split_ifs <;> positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-bb * ξ ^ 2) +
      Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) := hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' (gm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact gle ξ)
  have main := gauss_concentration_of_bound ((sample ν n).tilted (fun w => linW b w))
    (liftSum_measurable a r) hκ t gint
    (fun ξ => tilted_lift_profileB ν weights b a r hc hu₁ hdampT hθ ha Is hI ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / bb) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum gle).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / bb) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card * Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / bb) / Real.sqrt (π / (κ ^ 2 / 2)) + Real.exp (-(c * u₁ ^ 2)) ^ Is.card) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / bb / (π / (κ ^ 2 / 2)) = κ ^ 2 / (2 * bb) := by
            field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

end Section811
end OrdinaryWildThreeHalves
