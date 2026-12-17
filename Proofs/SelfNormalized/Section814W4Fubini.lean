/-
  (W4) route without shells: merging two independent samples (`sample_merge`, `lintegral_merge`),
  the half-sample Fubini bound `half_fubini`, and the per-column strip bound `colStrip_fubini`:
  tails of the two halves plus `e^{-s²} Z e^{1/2}` times the weighted moments of each half.
-/
import SelfNormalized.Section814W4Shell

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- Rows of `I` from `w`, the other rows from `w'`. -/
def mergeV (I : Finset (Fin n)) (w w' : Vec n) : Vec n := fun i => if i ∈ I then w i else w' i

theorem mergeV_measurable (I : Finset (Fin n)) :
    Measurable (fun p : Vec n × Vec n => mergeV I p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold mergeV
  by_cases h : i ∈ I
  · simp only [if_pos h]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [if_neg h]; exact (measurable_pi_apply i).comp measurable_snd

/-- **Merging two independent samples gives a sample.** -/
theorem sample_merge (ν : ProbabilityMeasure ℝ) (I : Finset (Fin n)) :
    Measure.map (fun p : Vec n × Vec n => mergeV I p.1 p.2) ((sample ν n).prod (sample ν n)) =
      sample ν n := by
  unfold sample
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (mergeV_measurable I) (MeasurableSet.univ_pi hs)]
  set s1 : Fin n → Set ℝ := fun i => if i ∈ I then s i else Set.univ
  set s2 : Fin n → Set ℝ := fun i => if i ∈ I then Set.univ else s i
  have e : (fun p : Vec n × Vec n => mergeV I p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
    ext ⟨w, w'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, mergeV, s1, s2]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : i ∈ I
        · have := h i; simp only [if_pos hi] at this ⊢; exact this
        · simp only [if_neg hi]; exact Set.mem_univ _
      · by_cases hi : i ∈ I
        · simp only [if_pos hi]; exact Set.mem_univ _
        · have := h i; simp only [if_neg hi] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ I
      · have := h1 i; simp only [if_pos hi] at this ⊢; exact this
      · have := h2 i; simp only [if_neg hi] at this ⊢; exact this
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp only [s1, s2, if_pos hi, measure_univ, mul_one]
  · simp only [s1, s2, if_neg hi, measure_univ, one_mul]

/-- **Fubini over the two halves.** -/
theorem lintegral_merge (ν : ProbabilityMeasure ℝ) (I : Finset (Fin n)) {Φ : Vec n → ENNReal}
    (hΦ : Measurable Φ) :
    ∫⁻ w, Φ w ∂sample ν n = ∫⁻ w, ∫⁻ w', Φ (mergeV I w w') ∂sample ν n ∂sample ν n := by
  conv_lhs => rw [← sample_merge ν I]
  rw [lintegral_map hΦ (mergeV_measurable I)]
  exact lintegral_prod _ (hΦ.comp (mergeV_measurable I)).aemeasurable

section halves
variable (I : Finset (Fin n)) (a w w' : Vec n)

theorem linW_merge_left : linW (restrictVec I a) (mergeV I w w') = linW (restrictVec I a) w := by
  unfold linW restrictVec mergeV
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem linW_merge_right :
    linW (restrictVec Iᶜ a) (mergeV I w w') = linW (restrictVec Iᶜ a) w' := by
  unfold linW restrictVec mergeV
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem quadQ_merge_left : quadQ (restrictVec I a) (mergeV I w w') = quadQ (restrictVec I a) w := by
  unfold quadQ restrictVec mergeV
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem liftSum_merge_left (s : ℝ) :
    liftSum (restrictVec I a) (fun i => -s * restrictVec I a i ^ 2 / 2) (mergeV I w w') =
      liftSum (restrictVec I a) (fun i => -s * restrictVec I a i ^ 2 / 2) w := by
  unfold liftSum restrictVec mergeV
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem liftSum_merge_right (s : ℝ) :
    liftSum (restrictVec Iᶜ a) (fun i => -s * restrictVec Iᶜ a i ^ 2 / 2) (mergeV I w w') =
      liftSum (restrictVec Iᶜ a) (fun i => -s * restrictVec Iᶜ a i ^ 2 / 2) w' := by
  unfold liftSum restrictVec mergeV
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem linW_split : linW a w = linW (restrictVec I a) w + linW (restrictVec Iᶜ a) w := by
  unfold linW restrictVec
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem liftSum_split (s : ℝ) :
    liftSum a (fun i => -s * a i ^ 2 / 2) w =
      liftSum (restrictVec I a) (fun i => -s * restrictVec I a i ^ 2 / 2) w +
        liftSum (restrictVec Iᶜ a) (fun i => -s * restrictVec Iᶜ a i ^ 2 / 2) w := by
  unfold liftSum restrictVec
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

end halves

theorem tilted_lift_profile2 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) (θ : ℝ) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hΞ : 0 ≤ Ξ) (ξ : ℝ) :
    ‖∫ w, Complex.exp (ξ * liftSum a r w * Complex.I) ∂(sample ν n).tilted (fun w => θ * linW a w)‖ ≤
      if |ξ| ≤ Ξ then Real.exp (-(c * (∑ i, a i ^ 2) * ξ ^ 2))
      else Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) := by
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
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff.symm.trans (by rfl), ← sum_neg_distrib]
    have : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ min ((ξ * a i) ^ 2) (u₁ ^ 2) := fun i => by
      refine le_min ?_ (ha i)
      have : Ξ ^ 2 ≤ ξ ^ 2 := by
        rw [← sq_abs ξ]; exact pow_le_pow_left₀ hΞ hξ.le 2
      calc Ξ ^ 2 * a i ^ 2 ≤ ξ ^ 2 * a i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = (ξ * a i) ^ 2 := by ring
    have hs : c * Ξ ^ 2 * ∑ i, a i ^ 2 ≤ ∑ i, c * min ((ξ * a i) ^ 2) (u₁ ^ 2) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (this i) hc.le
        linarith
    simp only [neg_neg]
    linarith

theorem tilted_lift_concentration2 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) (θ : ℝ) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hΞ : 0 ≤ Ξ) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
    ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum a r w - t| ≤ κ} ≤
      Real.exp (1 / 2) * (κ / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) + Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2))) := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  have hρ0 : 0 ≤ Real.exp (-(c * u₁ ^ 2)) := (Real.exp_pos _).le
  set S := ∑ i, a i ^ 2
  set b := c * S
  have hb : 0 < b := mul_pos hc hS
  set g : ℝ → ℝ := fun ξ => if |ξ| ≤ Ξ then Real.exp (-(b * ξ ^ 2)) else Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2))
  have hgauss := integrable_exp_neg_mul_sq (b := κ ^ 2 / 2) (by positivity)
  have hgb := integrable_exp_neg_mul_sq hb
  have gm : Measurable g := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  have gle : ∀ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.exp (-b * ξ ^ 2) + Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    have e1 : Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ ^ 2 / 2 * ξ ^ 2 := by positivity
      linarith
    have p1 := Real.exp_pos (-(κ ^ 2 / 2) * ξ ^ 2)
    have p2 := Real.exp_pos (-b * ξ ^ 2)
    have p3 : 0 ≤ Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) := (Real.exp_pos _).le
    simp only [g]
    split_ifs
    · have : Real.exp (-(b * ξ ^ 2)) = Real.exp (-b * ξ ^ 2) := by ring_nf
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left e1 p2.le]
    · nlinarith
  have gnn : ∀ ξ, 0 ≤ g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) := fun ξ => by
    simp only [g]; split_ifs <;> positivity
  have hsum : Integrable (fun ξ : ℝ => Real.exp (-b * ξ ^ 2) +
      Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) := hgb.add (hgauss.const_mul _)
  have gint : Integrable (fun ξ : ℝ => g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)) :=
    hsum.mono' (gm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (gnn ξ)]; exact gle ξ)
  have main := gauss_concentration_of_bound ((sample ν n).tilted (fun w => θ * linW a w))
    (liftSum_measurable a r) hκ t gint
    (fun ξ => tilted_lift_profile2 ν weights a r θ hc hu₁ hdampT hθ ha hΞ ξ)
  refine main.trans ?_
  have hint : ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) ≤
      Real.sqrt (π / b) + Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) * Real.sqrt (π / (κ ^ 2 / 2)) := by
    refine (integral_mono gint hsum gle).trans (le_of_eq ?_)
    rw [integral_add hgb (hgauss.const_mul _), integral_const_mul, integral_gaussian,
      integral_gaussian]
  have hK : ∫ ξ : ℝ, Real.exp (-(κ ^ 2 / 2) * ξ ^ 2) = Real.sqrt (π / (κ ^ 2 / 2)) :=
    integral_gaussian _
  rw [hK]
  have hKp : 0 < Real.sqrt (π / (κ ^ 2 / 2)) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) * ∫ ξ, g ξ * Real.exp (-(κ ^ 2 / 2) * ξ ^ 2)
      ≤ Real.exp (1 / 2) / Real.sqrt (π / (κ ^ 2 / 2)) *
          (Real.sqrt (π / b) + Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2)) * Real.sqrt (π / (κ ^ 2 / 2))) := by gcongr
    _ = Real.exp (1 / 2) * (Real.sqrt (π / b) / Real.sqrt (π / (κ ^ 2 / 2)) + Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2))) := by
          field_simp
          ring
    _ = _ := by
          congr 2
          rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ π / (κ ^ 2 / 2))]
          have : π / b / (π / (κ ^ 2 / 2)) = κ ^ 2 / (2 * b) := by
            field_simp; ring
          rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hκ.le]

/-- Concentration under a linear tilt, allowing a zero window. -/
theorem tilted_lift_concentration0 (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a r : Vec n) (θ : ℝ) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hΞ : 0 ≤ Ξ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
    ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum a r w - t| ≤ δ} ≤
      Real.exp (1 / 2) * (δ / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) +
        Real.exp (-(c * Ξ ^ 2 * ∑ i, a i ^ 2))) := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  rcases hδ.lt_or_eq with h | h
  · exact tilted_lift_concentration2 ν weights a r θ hc hu₁ hS hdampT hθ ha hΞ h t
  · subst h
    have hX : 0 < Real.sqrt (2 * (c * ∑ i, a i ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    have he := Real.exp_pos (1 / 2)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hk : 0 < ε * Real.sqrt (2 * (c * ∑ i, a i ^ 2)) / Real.exp (1 / 2) := by positivity
    have h1 := tilted_lift_concentration2 ν weights a r θ hc hu₁ hS hdampT hθ ha hΞ hk t
    have hm : ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum a r w - t| ≤ 0} ≤
        ((sample ν n).tilted (fun w => θ * linW a w)).real
          {w | |liftSum a r w - t| ≤ ε * Real.sqrt (2 * (c * ∑ i, a i ^ 2)) / Real.exp (1 / 2)} :=
      measureReal_mono (fun w hw => le_trans hw hk.le)
    refine hm.trans (h1.trans (le_of_eq ?_))
    field_simp
    ring

/-- **Half-sample Fubini bound.** The event `|X - s| ≤ 2s Q_I²` weighted by
`e^{s L} e^{κ|Q_I|}`: integrate the rows outside `I` first, where the lifted statistic is
concentrated under its own linear tilt. -/
theorem half_fubini (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a : Vec n) (I : Finset (Fin n)) {s κ c u₁ T₀ Ξ : ℝ} (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hc : 0 < c) (hu₁ : 0 < u₁) (hSJ : 0 < ∑ i, restrictVec Iᶜ a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * restrictVec Iᶜ a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * restrictVec Iᶜ a i ^ 2 ≤ u₁ ^ 2)
    (hΞ : 0 ≤ Ξ) :
    ∫ w, {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤
        2 * s * quadQ (restrictVec I a) w ^ 2}.indicator
      (fun w => Real.exp (s * linW a w) * Real.exp (κ * |quadQ (restrictVec I a) w|)) w ∂sample ν n ≤
      (∏ i, tiltNorm ν (s * restrictVec Iᶜ a i)) * Real.exp (1 / 2) *
        (2 * s / Real.sqrt (2 * (c * ∑ i, restrictVec Iᶜ a i ^ 2)) *
          (∫ w, Real.exp (s * linW (restrictVec I a) w) *
            (quadQ (restrictVec I a) w ^ 2 * Real.exp (κ * |quadQ (restrictVec I a) w|)) ∂sample ν n) +
         Real.exp (-(c * Ξ ^ 2 * ∑ i, restrictVec Iᶜ a i ^ 2)) *
          ∫ w, Real.exp (s * linW (restrictVec I a) w) *
            Real.exp (κ * |quadQ (restrictVec I a) w|) ∂sample ν n) := by
  set aI := restrictVec I a
  set aJ := restrictVec Iᶜ a
  set XI : Vec n → ℝ := liftSum aI (fun i => -s * aI i ^ 2 / 2)
  set XJ : Vec n → ℝ := liftSum aJ (fun i => -s * aJ i ^ 2 / 2)
  set QI : Vec n → ℝ := quadQ aI
  set ZJ := ∏ i, tiltNorm ν (s * aJ i)
  have hZJ : 0 < ZJ := tiltNorm_prod_pos ν weights s aJ
  set rt := Real.sqrt (2 * (c * ∑ i, aJ i ^ 2))
  set ρm := Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2))
  have hρm : 0 ≤ ρm := by positivity
  set S : Set (Vec n) := {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 2 * s * QI w ^ 2}
  set g : Vec n → ℝ := fun w => Real.exp (s * linW a w) * Real.exp (κ * |QI w|)
  have hXm := liftSum_measurable a (fun i => -s * a i ^ 2 / 2)
  have hQm : Measurable QI := quadQ_measurable aI
  have hSm : MeasurableSet S :=
    measurableSet_le (hXm.sub_const s).abs (measurable_const.mul (hQm.pow_const 2))
  have hgm : Measurable g := by
    have := linW_measurable a
    exact (by fun_prop : Measurable fun w => Real.exp (s * linW a w)).mul
      (Real.measurable_exp.comp (measurable_const.mul hQm.abs))
  have hΦm : Measurable (S.indicator g) := hgm.indicator hSm
  have hΦnn : ∀ w, 0 ≤ S.indicator g w := fun w =>
    Set.indicator_nonneg (fun w _ => by positivity) w
  -- the bound after integrating the second half
  set h : Vec n → ℝ := fun w => Real.exp (s * linW aI w) * Real.exp (κ * |QI w|) *
    (ZJ * (Real.exp (1 / 2) * (2 * s * QI w ^ 2 / rt + ρm)))
  have inner : ∀ w, ∫⁻ w', ENNReal.ofReal (S.indicator g (mergeV I w w')) ∂sample ν n ≤
      ENNReal.ofReal (h w) := fun w => by
    set A : Set (Vec n) := {w' | |XJ w' - (s - XI w)| ≤ 2 * s * QI w ^ 2}
    have hAm : MeasurableSet A :=
      measurableSet_le ((liftSum_measurable aJ _).sub_const _).abs measurable_const
    set cw := Real.exp (s * linW aI w) * Real.exp (κ * |QI w|)
    have hcw : 0 ≤ cw := by positivity
    have hpt : ∀ w', S.indicator g (mergeV I w w') =
        cw * A.indicator (fun w' => Real.exp (s * linW aJ w')) w' := fun w' => by
      have hX : liftSum a (fun i => -s * a i ^ 2 / 2) (mergeV I w w') = XI w + XJ w' := by
        rw [liftSum_split I a (mergeV I w w') s]
        simp only [XI, XJ, aI, aJ]
        rw [liftSum_merge_left, liftSum_merge_right]
      have hQ : QI (mergeV I w w') = QI w := quadQ_merge_left I a w w'
      have hL : linW a (mergeV I w w') = linW aI w + linW aJ w' := by
        rw [linW_split I a (mergeV I w w')]
        simp only [aI, aJ]
        rw [linW_merge_left, linW_merge_right]
      by_cases hw' : w' ∈ A
      · have hmem : mergeV I w w' ∈ S := by
          show |liftSum a (fun i => -s * a i ^ 2 / 2) (mergeV I w w') - s| ≤
            2 * s * QI (mergeV I w w') ^ 2
          rw [hX, hQ]
          have : XI w + XJ w' - s = XJ w' - (s - XI w) := by ring
          rw [this]; exact hw'
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw']
        simp only [g, cw]
        rw [hL, hQ, mul_add, Real.exp_add]
        ring
      · have hmem : mergeV I w w' ∉ S := by
          intro hS'
          apply hw'
          show |XJ w' - (s - XI w)| ≤ 2 * s * QI w ^ 2
          have h1 : |liftSum a (fun i => -s * a i ^ 2 / 2) (mergeV I w w') - s| ≤
              2 * s * QI (mergeV I w w') ^ 2 := hS'
          rw [hX, hQ] at h1
          have : XI w + XJ w' - s = XJ w' - (s - XI w) := by ring
          rw [this] at h1; exact h1
        rw [Set.indicator_of_not_mem hmem, Set.indicator_of_not_mem hw', mul_zero]
    simp_rw [hpt]
    have iA : Integrable (A.indicator (fun w' => Real.exp (s * linW aJ w'))) (sample ν n) :=
      (exp_linW_integrable ν weights s aJ).indicator hAm
    have hAnn : ∀ w', 0 ≤ A.indicator (fun w' => Real.exp (s * linW aJ w')) w' := fun w' =>
      Set.indicator_nonneg (fun w _ => (Real.exp_pos _).le) w'
    simp_rw [ENNReal.ofReal_mul hcw]
    rw [lintegral_const_mul _
      ((by have := linW_measurable aJ; fun_prop : Measurable fun w' => Real.exp (s * linW aJ w')).indicator hAm).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal iA (ae_of_all _ hAnn), ← ENNReal.ofReal_mul hcw]
    apply ENNReal.ofReal_le_ofReal
    simp only [h]
    apply mul_le_mul_of_nonneg_left _ hcw
    have hz : 0 < ∫ w', Real.exp (s * linW aJ w') ∂sample ν n := by
      rw [exp_linW_integral]; exact hZJ
    rw [indicator_exp_integral (sample ν n) (fun w' => s * linW aJ w') A hAm hz, exp_linW_integral]
    apply mul_le_mul_of_nonneg_left _ hZJ.le
    exact tilted_lift_concentration0 ν weights aJ _ s hc hu₁ hSJ hdampT hθ ha hΞ
      (by positivity) (s - XI w)
  -- integrability of the outer bound
  have hLI := linW_measurable aI
  have i2 := split_F_integrable ν weights s aI aI hκ
  have i0 : Integrable (fun w => Real.exp (s * linW aI w) * Real.exp (κ * |QI w|)) (sample ν n) := by
    refine ((splitTilt_integrable ν weights s κ aI aI).add
      (splitTilt_integrable ν weights s (-κ) aI aI)).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [Pi.add_apply, splitTilt, Real.exp_add]
      have hp := Real.exp_pos (s * linW aI w)
      rcases le_total 0 (QI w) with hq | hq
      · rw [abs_of_nonneg hq]
        have : 0 < Real.exp (s * linW aI w) * Real.exp (-κ * quadQ aI w) := by positivity
        simp only [QI] at this ⊢; linarith
      · rw [abs_of_nonpos hq]
        have : 0 < Real.exp (s * linW aI w) * Real.exp (κ * quadQ aI w) := by positivity
        simp only [QI] at this ⊢
        rw [show κ * -quadQ aI w = -κ * quadQ aI w by ring]; linarith
  have ih : Integrable h (sample ν n) := by
    have e : h = fun w => ZJ * Real.exp (1 / 2) * (2 * s / rt) *
        (Real.exp (s * linW aI w) * (QI w ^ 2 * Real.exp (κ * |QI w|))) +
        ZJ * Real.exp (1 / 2) * ρm * (Real.exp (s * linW aI w) * Real.exp (κ * |QI w|)) := by
      funext w; simp only [h]; ring
    rw [e]
    exact (i2.const_mul _).add (i0.const_mul _)
  have hnn : ∀ w, 0 ≤ h w := fun w => by simp only [h]; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΦnn) hΦm.aestronglyMeasurable]
  have hRHS : ∫ w, h w ∂sample ν n = ZJ * Real.exp (1 / 2) *
      (2 * s / rt * (∫ w, Real.exp (s * linW aI w) *
          (QI w ^ 2 * Real.exp (κ * |QI w|)) ∂sample ν n) +
        ρm * ∫ w, Real.exp (s * linW aI w) * Real.exp (κ * |QI w|) ∂sample ν n) := by
    have e : h = fun w => ZJ * Real.exp (1 / 2) * (2 * s / rt) *
        (Real.exp (s * linW aI w) * (QI w ^ 2 * Real.exp (κ * |QI w|))) +
        ZJ * Real.exp (1 / 2) * ρm * (Real.exp (s * linW aI w) * Real.exp (κ * |QI w|)) := by
      funext w; simp only [h]; ring
    rw [e, integral_add (i2.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul]
    ring
  rw [← hRHS]
  apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg hnn)
  rw [lintegral_merge ν I hΦm.ennreal_ofReal]
  refine (lintegral_mono inner).trans (le_of_eq ?_)
  exact (ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ hnn)).symm

/-- Weighted second-moment factor of a half (`κ = 2s²`). -/
def halfW (ν : ProbabilityMeasure ℝ) (B s ε : ℝ) (b : Vec n) : ℝ :=
  (Real.exp (2 * s ^ 2 * quadMean ν s b) + Real.exp (-(2 * s ^ 2 * quadMean ν s b))) *
    (8 / ε ^ 2 * Real.exp ((ε + 2 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) +
      2 * quadMean ν s b ^ 2 * Real.exp ((2 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)))

/-- Zeroth-moment factor of a half. -/
def halfV (ν : ProbabilityMeasure ℝ) (B s : ℝ) (b : Vec n) : ℝ :=
  Real.exp (2 * s ^ 2 * quadMean ν s b + (2 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) +
    Real.exp (-(2 * s ^ 2) * quadMean ν s b + (2 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4))

theorem halfW_nonneg (ν : ProbabilityMeasure ℝ) (B s ε : ℝ) (b : Vec n) : 0 ≤ halfW ν B s ε b := by
  unfold halfW; positivity

theorem halfV_nonneg (ν : ProbabilityMeasure ℝ) (B s : ℝ) (b : Vec n) : 0 ≤ halfV ν B s b := by
  unfold halfV; positivity

theorem tiltNorm_prod_split (ν : ProbabilityMeasure ℝ) (I : Finset (Fin n)) (s : ℝ) (a : Vec n) :
    (∏ i, tiltNorm ν (s * restrictVec I a i)) * ∏ i, tiltNorm ν (s * restrictVec Iᶜ a i) =
      ∏ i, tiltNorm ν (s * a i) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [restrictVec, h, tiltNorm_zero]

/-- Zeroth weighted moment of a half. -/
theorem half_zero_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (s : ℝ)
    (b : Vec n) (hrow : ∀ i, 2 * s ^ 2 * b i ^ 2 * (B ^ 2 + 1) ≤ 1) :
    ∫ w, Real.exp (s * linW b w) * Real.exp (2 * s ^ 2 * |quadQ b w|) ∂sample ν n ≤
      (∏ i, tiltNorm ν (s * b i)) * halfV ν B s b := by
  set κ := 2 * s ^ 2
  have hκ : 0 ≤ κ := by positivity
  have i1 := quad_mgf_integrable ν weights s κ b
  have i2 := quad_mgf_integrable ν weights s (-κ) b
  have hκr : ∀ μ, |μ| = κ → ∀ i, |μ * b i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun μ hμ i => by
    rw [abs_mul, hμ, abs_of_nonneg (sq_nonneg _)]; exact hrow i
  have f1 := quad_mgf_centered ν weights s κ b (hκr κ (abs_of_nonneg hκ))
  have f2 := quad_mgf_centered ν weights s (-κ) b (hκr (-κ) (by rw [abs_neg, abs_of_nonneg hκ]))
  have hpt : ∀ w, Real.exp (s * linW b w) * Real.exp (κ * |quadQ b w|) ≤
      Real.exp (s * linW b w + κ * quadQ b w) + Real.exp (s * linW b w + -κ * quadQ b w) :=
    fun w => by
      rw [Real.exp_add, Real.exp_add]
      have hp := Real.exp_pos (s * linW b w)
      rcases le_total 0 (quadQ b w) with hq | hq
      · rw [abs_of_nonneg hq]
        have : 0 < Real.exp (s * linW b w) * Real.exp (-κ * quadQ b w) := by positivity
        linarith
      · rw [abs_of_nonpos hq, show κ * -quadQ b w = -κ * quadQ b w by ring]
        have : 0 < Real.exp (s * linW b w) * Real.exp (κ * quadQ b w) := by positivity
        linarith
  have iL : Integrable (fun w => Real.exp (s * linW b w) * Real.exp (κ * |quadQ b w|))
      (sample ν n) := by
    refine (i1.add i2).mono' ?_ (ae_of_all _ fun w => ?_)
    · have := linW_measurable b; have := quadQ_measurable b
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hpt w
  have hle := integral_mono iL (i1.add i2) hpt
  have hadd := integral_add i1 i2
  refine hle.trans (le_of_eq_of_le hadd ?_)
  have e : (∏ i, tiltNorm ν (s * b i)) * halfV ν B s b =
      (∏ i, tiltNorm ν (s * b i)) * Real.exp (κ * quadMean ν s b +
          κ ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4) +
        (∏ i, tiltNorm ν (s * b i)) * Real.exp (-κ * quadMean ν s b +
          (-κ) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4) := by
    unfold halfV; rw [neg_sq]; simp only [κ]; ring_nf
  rw [e]
  exact add_le_add f1 f2

/-- **(W4) strip bound for one column, without shells.** -/
theorem colStrip_fubini (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) (I : Finset (Fin n)) {s ε c u₁ T₀ Ξ M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hc : 0 < c) (hu₁ : 0 < u₁) (hM : 0 < M)
    (hSI : 0 < ∑ i, restrictVec I a i ^ 2) (hSJ : 0 < ∑ i, restrictVec Iᶜ a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hΞ : 0 ≤ Ξ)
    (hrow : ∀ i, (ε + 2 * s ^ 2) * a i ^ 2 * (B ^ 2 + 1) ≤ 1)
    (hMa : ∀ i, a i ^ 2 ≤ M) (h4 : ∑ i, a i ^ 4 ≤ M) :
    (sample ν n).real (colStrip a s) ≤
      4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
      Real.exp (-s ^ 2) * (∏ i, tiltNorm ν (s * a i)) * Real.exp (1 / 2) *
        (2 * s / Real.sqrt (2 * (c * ∑ i, restrictVec Iᶜ a i ^ 2)) * halfW ν B s ε (restrictVec I a) +
          Real.exp (-(c * Ξ ^ 2 * ∑ i, restrictVec Iᶜ a i ^ 2)) * halfV ν B s (restrictVec I a) +
         (2 * s / Real.sqrt (2 * (c * ∑ i, restrictVec I a i ^ 2)) * halfW ν B s ε (restrictVec Iᶜ a) +
          Real.exp (-(c * Ξ ^ 2 * ∑ i, restrictVec I a i ^ 2)) * halfV ν B s (restrictVec Iᶜ a))) := by
  set aI := restrictVec I a
  set aJ := restrictVec Iᶜ a
  set κ := 2 * s ^ 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set X := liftSum a (fun i => -s * a i ^ 2 / 2)
  set ZI := ∏ i, tiltNorm ν (s * aI i)
  set ZJ := ∏ i, tiltNorm ν (s * aJ i)
  have hZI : 0 < ZI := tiltNorm_prod_pos ν weights s aI
  have hZJ : 0 < ZJ := tiltNorm_prod_pos ν weights s aJ
  have hZ : ZI * ZJ = ∏ i, tiltNorm ν (s * a i) := tiltNorm_prod_split ν I s a
  have sqI := restrictVec_sq_le I a
  have sqJ := restrictVec_sq_le Iᶜ a
  have hrI : ∀ i, (ε + κ) * aI i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqI i) (by positivity))
      (by positivity)) (hrow i)
  have hrJ : ∀ i, (ε + κ) * aJ i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqJ i) (by positivity))
      (by positivity)) (hrow i)
  have hrI' : ∀ i, 2 * s ^ 2 * aI i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : κ ≤ ε + κ) (sq_nonneg _)) (by positivity)) (hrI i)
  have hrJ' : ∀ i, 2 * s ^ 2 * aJ i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : κ ≤ ε + κ) (sq_nonneg _)) (by positivity)) (hrJ i)
  have absI : ∀ i, |aI i| ≤ |a i| := fun i => by
    simp only [aI, restrictVec]; split_ifs <;> simp
  have absJ : ∀ i, |aJ i| ≤ |a i| := fun i => by
    simp only [aJ, restrictVec]; split_ifs <;> simp
  have hθI : ∀ i, |s * aI i| ≤ T₀ := fun i => le_trans (by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (absI i) (abs_nonneg _)) (hθ i)
  have hθJ : ∀ i, |s * aJ i| ≤ T₀ := fun i => le_trans (by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (absJ i) (abs_nonneg _)) (hθ i)
  have haI : ∀ i, Ξ ^ 2 * aI i ^ 2 ≤ u₁ ^ 2 := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (sqI i) (sq_nonneg _)) (ha i)
  have haJ : ∀ i, Ξ ^ 2 * aJ i ^ 2 ≤ u₁ ^ 2 := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (sqJ i) (sq_nonneg _)) (ha i)
  -- the two half integrals
  have FI := half_fubini ν weights a I hs.le hκ hc hu₁ hSJ hdampT hθJ haJ hΞ
  have FJ := half_fubini ν weights a Iᶜ hs.le hκ hc hu₁ (by rw [compl_compl]; exact hSI) hdampT
    (by rw [compl_compl]; exact hθI) (by rw [compl_compl]; exact haI) hΞ
  rw [compl_compl] at FJ
  have W2I := quad_sq_exp_le ν weights s aI hε hκ hrI
  have W2J := quad_sq_exp_le ν weights s aJ hε hκ hrJ
  have W0I := half_zero_le ν weights s aI hrI'
  have W0J := half_zero_le ν weights s aJ hrJ'
  -- pointwise domination on the inner event
  set SI : Set (Vec n) := {w | |X w - s| ≤ 2 * s * quadQ aI w ^ 2}
  set SJ : Set (Vec n) := {w | |X w - s| ≤ 2 * s * quadQ aJ w ^ 2}
  set gI : Vec n → ℝ := fun w => Real.exp (s * linW a w) * Real.exp (κ * |quadQ aI w|)
  set gJ : Vec n → ℝ := fun w => Real.exp (s * linW a w) * Real.exp (κ * |quadQ aJ w|)
  set E : Set (Vec n) := colStrip a s ∩ {w | |quadQ aI w| ≤ 1 / 2 ∧ |quadQ aJ w| ≤ 1 / 2}
  have hXm : Measurable X := liftSum_measurable a _
  have hEm : MeasurableSet E := by
    refine (measurableSet_le (hXm.sub_const s).abs
      ((measurable_const.mul ((quadQ_measurable a).pow_const 2)).div_const 2)).inter
      ((measurableSet_le (quadQ_measurable aI).abs measurable_const).inter
        (measurableSet_le (quadQ_measurable aJ).abs measurable_const))
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤
      Real.exp (-s ^ 2) * (SI.indicator gI w + SJ.indicator gJ w) := fun w => by
    have nI : 0 ≤ SI.indicator gI w := Set.indicator_nonneg (fun w _ => by positivity) w
    have nJ : 0 ≤ SJ.indicator gJ w := Set.indicator_nonneg (fun w _ => by positivity) w
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      obtain ⟨hst, hqI, hqJ⟩ := hw
      have hst' : |X w - s| ≤ s * quadQ a w ^ 2 / 2 := hst
      have hsplit := quadQ_split I a w
      have hL := linW_eq_lift a s w
      -- one of the two halves dominates
      have key : ∀ (q q' : ℝ), quadQ a w = q + q' → |q'| ≤ |q| → |q| ≤ 1 / 2 →
          |X w - s| ≤ 2 * s * q ^ 2 ∧
            1 ≤ Real.exp (-s ^ 2) * (Real.exp (s * linW a w) * Real.exp (κ * |q|)) :=
        fun q q' hqq h1 h2 => by
          have hQ : |quadQ a w| ≤ 2 * |q| := by rw [hqq]; exact (abs_add _ _).trans (by linarith)
          have hQ2 : quadQ a w ^ 2 ≤ 4 * q ^ 2 := by
            have h3 := pow_le_pow_left₀ (abs_nonneg _) hQ 2
            rw [sq_abs, mul_pow, sq_abs] at h3; linarith
          have hwin : |X w - s| ≤ 2 * s * q ^ 2 := by
            have h3 := mul_le_mul_of_nonneg_left hQ2 hs.le
            exact hst'.trans (by linarith)
          refine ⟨hwin, ?_⟩
          rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
          have a1 := (abs_le.mp hwin).1
          have a2 : -(2 * |q|) ≤ quadQ a w := (abs_le.mp hQ).1
          have hq2 : q ^ 2 ≤ |q| / 2 := by
            calc q ^ 2 = |q| * |q| := by rw [← sq_abs, sq]
              _ ≤ |q| * (1 / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg q)
              _ = |q| / 2 := by ring
          have h3 := mul_le_mul_of_nonneg_left hq2 hs.le
          have h4 : s / 2 * -(2 * |q|) ≤ s / 2 * quadQ a w :=
            mul_le_mul_of_nonneg_left a2 (by linarith)
          have hlin : s - 2 * s * |q| ≤ linW a w := by
            rw [hL]
            simp only [X] at a1
            linarith only [a1, h3, h4]
          have h5 := mul_le_mul_of_nonneg_left hlin hs.le
          rw [hκdef]
          linarith only [h5, show s * (s - 2 * s * |q|) = s ^ 2 - 2 * s ^ 2 * |q| by ring]
      rcases le_total |quadQ aJ w| |quadQ aI w| with hle | hle
      · obtain ⟨hwin, hexp⟩ := key (quadQ aI w) (quadQ aJ w) hsplit hle hqI
        rw [Set.indicator_of_mem (show w ∈ SI from hwin), mul_add]
        have := mul_nonneg (Real.exp_pos (-s ^ 2)).le nJ
        exact le_add_of_le_of_nonneg hexp this
      · obtain ⟨hwin, hexp⟩ := key (quadQ aJ w) (quadQ aI w) (by rw [hsplit]; ring) hle hqJ
        rw [Set.indicator_of_mem (show w ∈ SJ from hwin), mul_add]
        have := mul_nonneg (Real.exp_pos (-s ^ 2)).le nI
        exact le_add_of_nonneg_of_le this hexp
    · rw [Set.indicator_of_not_mem hw]; positivity
  -- integrability of the dominating functions
  have igI : Integrable (SI.indicator gI) (sample ν n) := by
    refine Integrable.indicator ?_ (measurableSet_le (hXm.sub_const s).abs
      (measurable_const.mul ((quadQ_measurable aI).pow_const 2)))
    have i0 := splitTilt_integrable ν weights s κ a aI
    have i0' := splitTilt_integrable ν weights s (-κ) a aI
    refine (i0.add i0').mono' ?_ (ae_of_all _ fun w => ?_)
    · have := linW_measurable a; have := quadQ_measurable aI
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [Pi.add_apply, splitTilt, gI, Real.exp_add]
      have hp := Real.exp_pos (s * linW a w)
      rcases le_total 0 (quadQ aI w) with hq | hq
      · rw [abs_of_nonneg hq]
        have : 0 < Real.exp (s * linW a w) * Real.exp (-κ * quadQ aI w) := by positivity
        linarith
      · rw [abs_of_nonpos hq, show κ * -quadQ aI w = -κ * quadQ aI w by ring]
        have : 0 < Real.exp (s * linW a w) * Real.exp (κ * quadQ aI w) := by positivity
        linarith
  have igJ : Integrable (SJ.indicator gJ) (sample ν n) := by
    refine Integrable.indicator ?_ (measurableSet_le (hXm.sub_const s).abs
      (measurable_const.mul ((quadQ_measurable aJ).pow_const 2)))
    have i0 := splitTilt_integrable ν weights s κ a aJ
    have i0' := splitTilt_integrable ν weights s (-κ) a aJ
    refine (i0.add i0').mono' ?_ (ae_of_all _ fun w => ?_)
    · have := linW_measurable a; have := quadQ_measurable aJ
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [Pi.add_apply, splitTilt, gJ, Real.exp_add]
      have hp := Real.exp_pos (s * linW a w)
      rcases le_total 0 (quadQ aJ w) with hq | hq
      · rw [abs_of_nonneg hq]
        have : 0 < Real.exp (s * linW a w) * Real.exp (-κ * quadQ aJ w) := by positivity
        linarith
      · rw [abs_of_nonpos hq, show κ * -quadQ aJ w = -κ * quadQ aJ w by ring]
        have : 0 < Real.exp (s * linW a w) * Real.exp (κ * quadQ aJ w) := by positivity
        linarith
  have hEP : (sample ν n).real E ≤ Real.exp (-s ^ 2) *
      ((∫ w, SI.indicator gI w ∂sample ν n) + ∫ w, SJ.indicator gJ w ∂sample ν n) := by
    have hE : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
      rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]
    rw [hE, ← integral_add igI igJ, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
      ((igI.add igJ).const_mul _) (ae_of_all _ hpt)
  -- tails
  have t1 := half_tail ν weights hB aI hM (fun i => (sqI i).trans (hMa i))
    ((restrictVec_quart_le I a).trans h4)
  have t2 := half_tail ν weights hB aJ hM (fun i => (sqJ i).trans (hMa i))
    ((restrictVec_quart_le Iᶜ a).trans h4)
  have hcov : colStrip a s ⊆ {w | 1 / 2 < |quadQ aI w|} ∪ {w | 1 / 2 < |quadQ aJ w|} ∪ E :=
    fun w hw => by
      by_cases h1 : 1 / 2 < |quadQ aI w|
      · left; left; exact h1
      by_cases h2 : 1 / 2 < |quadQ aJ w|
      · left; right; exact h2
      push_neg at h1 h2
      right; exact ⟨hw, h1, h2⟩
  have u1 := measureReal_union_le (μ := sample ν n)
    ({w | 1 / 2 < |quadQ aI w|} ∪ {w | 1 / 2 < |quadQ aJ w|}) E
  have u2 := measureReal_union_le (μ := sample ν n) {w | 1 / 2 < |quadQ aI w|} {w | 1 / 2 < |quadQ aJ w|}
  have hm := measureReal_mono (μ := sample ν n) hcov
  -- assemble the half bounds
  set ρ₁ := Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2))
  set ρ₂ := Real.exp (-(c * Ξ ^ 2 * ∑ i, aI i ^ 2))
  set rI := Real.sqrt (2 * (c * ∑ i, aI i ^ 2))
  set rJ := Real.sqrt (2 * (c * ∑ i, aJ i ^ 2))
  have hW2I : ∫ w, Real.exp (s * linW aI w) * (quadQ aI w ^ 2 * Real.exp (κ * |quadQ aI w|))
      ∂sample ν n ≤ ZI * halfW ν B s ε aI := by
    refine W2I.trans (le_of_eq ?_); unfold halfW; ring
  have hW2J : ∫ w, Real.exp (s * linW aJ w) * (quadQ aJ w ^ 2 * Real.exp (κ * |quadQ aJ w|))
      ∂sample ν n ≤ ZJ * halfW ν B s ε aJ := by
    refine W2J.trans (le_of_eq ?_); unfold halfW; ring
  have bI : ∫ w, SI.indicator gI w ∂sample ν n ≤
      ZJ * Real.exp (1 / 2) * (2 * s / rJ * (ZI * halfW ν B s ε aI) + ρ₁ * (ZI * halfV ν B s aI)) := by
    refine FI.trans ?_
    gcongr
  have bJ : ∫ w, SJ.indicator gJ w ∂sample ν n ≤
      ZI * Real.exp (1 / 2) * (2 * s / rI * (ZJ * halfW ν B s ε aJ) + ρ₂ * (ZJ * halfV ν B s aJ)) := by
    refine FJ.trans ?_
    gcongr
  have hfin : Real.exp (-s ^ 2) * ((∫ w, SI.indicator gI w ∂sample ν n) +
      ∫ w, SJ.indicator gJ w ∂sample ν n) ≤
      Real.exp (-s ^ 2) * (ZI * ZJ) * Real.exp (1 / 2) *
        (2 * s / rJ * halfW ν B s ε aI + ρ₁ * halfV ν B s aI +
          (2 * s / rI * halfW ν B s ε aJ + ρ₂ * halfV ν B s aJ)) := by
    have := add_le_add bI bJ
    calc _ ≤ Real.exp (-s ^ 2) * (ZJ * Real.exp (1 / 2) *
            (2 * s / rJ * (ZI * halfW ν B s ε aI) + ρ₁ * (ZI * halfV ν B s aI)) +
          ZI * Real.exp (1 / 2) *
            (2 * s / rI * (ZJ * halfW ν B s ε aJ) + ρ₂ * (ZJ * halfV ν B s aJ))) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = _ := by ring
  rw [hZ] at hfin
  linarith [hm, u1, u2, t1, t2, hEP, hfin]

end Section811
end OrdinaryWildThreeHalves
