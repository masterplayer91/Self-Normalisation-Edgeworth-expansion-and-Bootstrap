/-
  §8.12, the per-row Lipschitz bound averaged over the rest of the Gaussian vector.
  * `std_ge_eq`, `orthant_prob`: under `N ~ N(0, I)`, `P(∀ j, tⱼ ≤ wⱼ + √λ Nⱼ) = ∏ⱼ Φ((wⱼ - tⱼ)/√λ)`;
  * `mixed_row_lip`: `row_lip` averaged over an arbitrary law of the offsets `c(y)` (Fubini);
  * `orthant_row_lip`: the same statement for orthant indicators of `Y + √λ N + α G + β Z`, i.e.
    the threshold shift `δ` of the orthant probability against a cubic Hermite row weight costs
    `|ι| · 3(δ/√λ) · (Σⱼ (|αⱼ| + |βⱼ|)/√λ)³ · E[|He_a He_b| (|G| + |Z|)³]`.
-/
import SelfNormalized.Section812Jet

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open WildCountSupport.ScalarEdgeworth in
theorem std_ge_eq (x : ℝ) : (gaussianReal 0 1).real (Ici x) = Φc (-x) := by
  have hm : (gaussianReal 0 1).map (fun y => -1 * y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul]; congr 1 <;> simp
  rw [← hm, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have : (fun y : ℝ => -1 * y) ⁻¹' Ici x = Iic (-x) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [this]; rfl

theorem orthant_prob {ι : Type*} [Fintype ι] {lam : ℝ} (hl : 0 < lam) (w t : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {z | ∀ j, t j ≤ w j + √lam * z j} =
      ∏ j, Φc ((w j - t j) / √lam) := by
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  have e : {z : ι → ℝ | ∀ j, t j ≤ w j + √lam * z j} =
      Set.univ.pi fun j => Ici ((t j - w j) / √lam) := by
    ext z; simp only [mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici]
    refine forall_congr' fun j => ?_
    rw [div_le_iff₀ hs]; constructor <;> intro h <;> linarith
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← measureReal_def, std_ge_eq]; congr 1; ring

theorem cdf_measurable : Measurable Φc := cdf_contDiff.continuous.measurable

theorem mixed_row_lip {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    (σ : Measure Ω) [IsProbabilityMeasure σ] (c : Ω → ι → ℝ) (hc : Measurable c)
    (a b : ℕ) (hab : a + b = 3) (α β : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ q : ℝ × ℝ, he a q.1 * he b q.2 * ∫ y, (∏ j, Φc (c y j + δ + (α j * q.1 + β j * q.2)) -
        ∏ j, Φc (c y j + (α j * q.1 + β j * q.2))) ∂σ
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      Fintype.card ι * (3 * δ) * (∑ j, (|α j| + |β j|)) ^ 3 *
        ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * (|q.1| + |q.2|) ^ 3
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set H : ℝ × ℝ → Ω → ℝ := fun q y => ∏ j, Φc (c y j + δ + (α j * q.1 + β j * q.2)) -
        ∏ j, Φc (c y j + (α j * q.1 + β j * q.2))
  set Q : ℝ × ℝ → ℝ := fun q => he a q.1 * he b q.2
  have hHm : Measurable (Function.uncurry H) := by
    have hcj : ∀ j, Measurable fun p : (ℝ × ℝ) × Ω => c p.2 j :=
      fun j => (measurable_pi_apply j).comp (hc.comp measurable_snd)
    have hq1 : Measurable fun p : (ℝ × ℝ) × Ω => p.1.1 := measurable_fst.comp measurable_fst
    have hq2 : Measurable fun p : (ℝ × ℝ) × Ω => p.1.2 := measurable_snd.comp measurable_fst
    refine (Finset.measurable_prod _ fun j _ => ?_).sub (Finset.measurable_prod _ fun j _ => ?_)
    · exact cdf_measurable.comp (((hcj j).add measurable_const).add
        ((hq1.const_mul _).add (hq2.const_mul _)))
    · exact cdf_measurable.comp ((hcj j).add ((hq1.const_mul _).add (hq2.const_mul _)))
  have hHb : ∀ q y, |H q y| ≤ 2 := fun q y => by
    refine (abs_sub _ _).trans ?_
    linarith [abs_prod_cdf_le Finset.univ (fun j => c y j + δ + (α j * q.1 + β j * q.2)),
      abs_prod_cdf_le Finset.univ (fun j => c y j + (α j * q.1 + β j * q.2))]
  have hQi : Integrable Q μ := (he_mono_integrable a b 0 0).congr (ae_of_all _ fun q => by simp [Q])
  have hQm : Measurable Q := ((he_measurable a).comp measurable_fst).mul
    ((he_measurable b).comp measurable_snd)
  have hint : Integrable (Function.uncurry fun q y => Q q * H q y) (μ.prod σ) := by
    refine Integrable.mono' ((hQi.norm.const_mul 2).mul_prod (integrable_const (1 : ℝ)))
      ((hQm.comp measurable_fst).mul hHm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖Q p.1 * H p.1 p.2‖ ≤ 2 * ‖Q p.1‖ * 1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    have := hHb p.1 p.2
    nlinarith [abs_nonneg (Q p.1)]
  have e1 : (fun q => Q q * ∫ y, H q y ∂σ) = fun q => ∫ y, Q q * H q y ∂σ :=
    funext fun q => (integral_const_mul _ _).symm
  show |∫ q, Q q * ∫ y, H q y ∂σ ∂μ| ≤ _
  rw [e1, integral_integral_swap hint]
  have bound : ∀ y, ‖∫ q, Q q * H q y ∂μ‖ ≤ Fintype.card ι * (3 * δ) *
      (∑ j, (|α j| + |β j|)) ^ 3 * ∫ q, |Q q| * (|q.1| + |q.2|) ^ 3 ∂μ := fun y => by
    have := row_lip a b hab Finset.univ (c y) α β hδ
    simpa [Real.norm_eq_abs, H, Q, Finset.card_univ] using this
  have := norm_integral_le_of_norm_le_const (μ := σ) (ae_of_all _ bound)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

theorem orthant_set_measurable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    (f : X → ι → ℝ) (hf : Measurable f) (t : ι → ℝ) :
    MeasurableSet {x | ∀ j, t j ≤ f x j} := by
  have : {x | ∀ j, t j ≤ f x j} = ⋂ j, {x | t j ≤ f x j} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
    ((measurable_pi_apply j).comp hf)

/-- Integrating out the independent `√λ N` part of an orthant event. -/
theorem prod_orthant_eq {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (σ : Measure Ω) [IsProbabilityMeasure σ] (Y : Ω → ι → ℝ) (hY : Measurable Y)
    {lam : ℝ} (hl : 0 < lam) (t : ι → ℝ) :
    (σ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).real
        {p | ∀ j, t j ≤ Y p.1 j + √lam * p.2 j} =
      ∫ y, ∏ j, Φc ((Y y j - t j) / √lam) ∂σ := by
  set γι := Measure.pi fun _ : ι => gaussianReal 0 1
  haveI : IsProbabilityMeasure γι := Measure.pi.instIsProbabilityMeasure _
  have hS : MeasurableSet {p : Ω × (ι → ℝ) | ∀ j, t j ≤ Y p.1 j + √lam * p.2 j} :=
    orthant_set_measurable (fun p : Ω × (ι → ℝ) => fun j => Y p.1 j + √lam * p.2 j)
      (measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp (hY.comp measurable_fst)).add
        (((measurable_pi_apply j).comp measurable_snd).const_mul _)) t
  have hi : Integrable ({p : Ω × (ι → ℝ) | ∀ j, t j ≤ Y p.1 j + √lam * p.2 j}.indicator
      (1 : Ω × (ι → ℝ) → ℝ)) (σ.prod γι) := (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hz : MeasurableSet {z : ι → ℝ | ∀ j, t j ≤ Y y j + √lam * z j} :=
    orthant_set_measurable (fun z : ι → ℝ => fun j => Y y j + √lam * z j)
      (measurable_pi_lambda _ fun j => measurable_const.add
        ((measurable_pi_apply j).const_mul _)) t
  have e : (fun z => {p : Ω × (ι → ℝ) | ∀ j, t j ≤ Y p.1 j + √lam * p.2 j}.indicator 1 (y, z)) =
      fun z => {z : ι → ℝ | ∀ j, t j ≤ Y y j + √lam * z j}.indicator (1 : (ι → ℝ) → ℝ) z := by
    funext z; simp only [Set.indicator, mem_setOf_eq, Pi.one_apply]
  simp only at e ⊢
  rw [e, integral_indicator_one hz, orthant_prob hl]

theorem prod_cdf_integrable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (σ : Measure Ω) [IsProbabilityMeasure σ] (f : Ω → ι → ℝ) (hf : Measurable f) :
    Integrable (fun y => ∏ j, Φc (f y j)) σ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun y => ?_)
  · exact (Finset.measurable_prod _ fun j _ =>
      cdf_measurable.comp ((measurable_pi_apply j).comp hf)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_prod_cdf_le Finset.univ _

/-- **Per-row Lipschitz bound for orthant probabilities.** The rest of the Gaussian vector is
`Y + √λ N` with `N ~ N(0, I)` independent of `Y`; the row contributes `α G + β Z`. Lowering all
thresholds by `δ` changes the Hermite-weighted orthant probability by at most
`|ι| · 3(δ/√λ) · (Σⱼ (|αⱼ/√λ| + |βⱼ/√λ|))³ · E[|He_a He_b| (|G| + |Z|)³]`. -/
theorem orthant_row_lip {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    (σ : Measure Ω) [IsProbabilityMeasure σ] (Y : Ω → ι → ℝ) (hY : Measurable Y)
    {lam : ℝ} (hl : 0 < lam) (t : ι → ℝ) (a b : ℕ) (hab : a + b = 3) (α β : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ q : ℝ × ℝ, he a q.1 * he b q.2 *
        ((σ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).real
          {p | ∀ j, t j - δ ≤ Y p.1 j + (α j * q.1 + β j * q.2) + √lam * p.2 j} -
         (σ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).real
          {p | ∀ j, t j ≤ Y p.1 j + (α j * q.1 + β j * q.2) + √lam * p.2 j})
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      Fintype.card ι * (3 * (δ / √lam)) * (∑ j, (|α j / √lam| + |β j / √lam|)) ^ 3 *
        ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * (|q.1| + |q.2|) ^ 3
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  set c : Ω → ι → ℝ := fun y j => (Y y j - t j) / √lam
  have hc : Measurable c := measurable_pi_lambda _ fun j =>
    (((measurable_pi_apply j).comp hY).sub measurable_const).div_const _
  have hYq : ∀ q : ℝ × ℝ, Measurable fun y => fun j => Y y j + (α j * q.1 + β j * q.2) :=
    fun q => measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp hY).add measurable_const
  have hf : ∀ (q : ℝ × ℝ) (t' : ι → ℝ),
      Measurable fun y => fun j => (Y y j + (α j * q.1 + β j * q.2) - t' j) / √lam :=
    fun q t' => measurable_pi_lambda _ fun j =>
      ((((measurable_pi_apply j).comp hY).add measurable_const).sub measurable_const).div_const _
  have key : ∀ q : ℝ × ℝ,
      (σ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).real
          {p | ∀ j, t j - δ ≤ Y p.1 j + (α j * q.1 + β j * q.2) + √lam * p.2 j} -
       (σ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).real
          {p | ∀ j, t j ≤ Y p.1 j + (α j * q.1 + β j * q.2) + √lam * p.2 j} =
      ∫ y, (∏ j, Φc (c y j + δ / √lam + (α j / √lam * q.1 + β j / √lam * q.2)) -
        ∏ j, Φc (c y j + (α j / √lam * q.1 + β j / √lam * q.2))) ∂σ := fun q => by
    rw [prod_orthant_eq σ _ (hYq q) hl (fun j => t j - δ), prod_orthant_eq σ _ (hYq q) hl t,
      ← integral_sub (prod_cdf_integrable σ _ (hf q (fun j => t j - δ))) (prod_cdf_integrable σ _ (hf q t))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e1 : ∀ j, (Y y j + (α j * q.1 + β j * q.2) - (t j - δ)) / √lam =
        c y j + δ / √lam + (α j / √lam * q.1 + β j / √lam * q.2) := fun j => by
      simp only [c]; field_simp; ring
    have e2 : ∀ j, (Y y j + (α j * q.1 + β j * q.2) - t j) / √lam =
        c y j + (α j / √lam * q.1 + β j / √lam * q.2) := fun j => by
      simp only [c]; field_simp; ring
    simp only [e1, e2]
  simp_rw [key]
  exact mixed_row_lip σ c hc a b hab (fun j => α j / √lam) (fun j => β j / √lam)
    (div_nonneg hδ hs.le)

end Section811
end OrdinaryWildThreeHalves
