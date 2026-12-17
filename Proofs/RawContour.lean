import Self_Normalized_Bootstrap
section
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.CutProjection

/-- A common positive row tilt of a finite iid experiment is precisely the
product likelihood, even on measurable events that couple all observations. -/
theorem iid_product_likelihood {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (W : Ω → ℝ)  (iW : Integrable W μ)
    (nz : ∀ x, 0 ≤ W x)
    [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (W x)))] (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.withDensity (fun x => ENNReal.ofReal (W x))) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, W (x i))) := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (W x))
  letI : ∀ _ : Fin n, SigmaFinite ν := fun _ => inferInstanceAs
    (SigmaFinite (μ.withDensity (fun x => ENNReal.ofReal (W x))))
  apply @Measure.pi_eq _ _ _ _ (fun _ : Fin n => ν) _
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  letI Z (i : Fin n) : MeasureSpace Ω := ⟨μ.restrict (s i)⟩
  letI (i : Fin n) : SigmaFinite (@volume Ω (Z i)) :=
    inferInstanceAs (SigmaFinite (μ.restrict (s i)))
  have iWr (i : Fin n) : Integrable W (μ.restrict (s i)) := iW.restrict
  have iP := @Integrable.fintype_prod_dep ℝ _ (Fin n) _ (fun _ => Ω)
    (fun _ => W) Z _ iWr
  have fact := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Ω)
    (fun _ => W) Z _
  change Integrable (fun x : Fin n → Ω => ∏ i, W (x i)) (Measure.pi (fun i => μ.restrict (s i))) at iP
  change (∫ x, ∏ i, W (x i) ∂Measure.pi (fun i => μ.restrict (s i))) = ∏ i, ∫ x, W x ∂μ.restrict (s i) at fact
  rw [← ofReal_integral_eq_lintegral_ofReal iP (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => nz (x i))))]
  rw [fact, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl; intro i _
    dsimp only [ν]
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal (iWr i) (ae_of_all _ nz)]
  · exact fun i _ => integral_nonneg nz

/-- Undoing a bounded exponential row tilt in an arbitrary complex
observable costs the actual row normalizer to the power n. -/
theorem undo_iid_exponential_tilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) {B : ℝ} (hb : 0 ≤ B)
    (bd : ∀ x, |f x| ≤ B) (n : ℕ) (G : (Fin n → Ω) → ℂ) :
    let Z := ∫ x, Real.exp (f x) ∂μ
    let W := likelihood μ f
    (∫ x, (Real.exp (∑ i, f (x i)):ℂ)*G x ∂Measure.pi (fun _ : Fin n => μ)) =
      (Z:ℂ)^n * ∫ x, G x ∂Measure.pi (fun _ : Fin n => μ.withDensity
        (fun x => ENNReal.ofReal (W x))) := by
  intro Z W
  obtain ⟨mW,iW,nW,ip,_⟩ := normalized_tilt μ f hf B hb bd
  letI : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (W x))) := ip
  have ei : Integrable (fun x => Real.exp (f x)) μ :=
    (integrable_const (μ:=μ) (Real.exp B)).mono' hf.exp.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (bd x)))
  have zp : 0 < Z := by
    have lb := integral_mono (μ:=μ) (integrable_const (Real.exp (-B))) ei
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (bd x)).1)
    simpa [Z] using (lt_of_lt_of_le (by simp [Real.exp_pos] : 0 < ∫ _ : Ω, Real.exp (-B) ∂μ) lb)
  have hmProd : Measurable (fun x : Fin n → Ω => ENNReal.ofReal (∏ i, W (x i))) :=
    (Finset.measurable_prod _ (fun i _ => mW.comp (measurable_pi_apply i))).ennreal_ofReal
  rw [iid_product_likelihood μ W iW nW n, integral_withDensity_eq_integral_toReal_smul hmProd
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro x
  dsimp only
  have pr : 0 ≤ ∏ i, W (x i) := Finset.prod_nonneg (fun i _ => nW _)
  rw [ENNReal.toReal_ofReal pr]
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp only [W, likelihood, Real.exp_sum, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  change _ = Z^n * (_ / Z^n)
  field_simp
end SelfNormalized.CutProjection
end
end
