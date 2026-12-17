import SelfNormalized.Section838FouWindow
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace Section811
theorem pi_gaussian_density {k : ℕ} (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun j => gaussianReal (m j) v) =
      volume.withDensity (fun y : Fin k → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal (m j) v (y j))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator
      (fun y : Fin k → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal (m j) v (y j))) =
      fun y => ENNReal.ofReal (∏ j, (s j).indicator (gaussianPDFReal (m j) v) (y j)) := by
    funext y
    by_cases h : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (h j (Set.mem_univ j))]
    · rw [Set.indicator_of_not_mem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_not_mem hj _)]
      simp
  rw [hind]
  have hint : Integrable (fun y : Fin k → ℝ => ∏ j, (s j).indicator (gaussianPDFReal (m j) v) (y j)) :=
    Integrable.fintype_prod (f := fun j => (s j).indicator (gaussianPDFReal (m j) v))
      fun j => (integrable_gaussianPDFReal _ _).indicator (hs j)
  have hnn : 0 ≤ᵐ[volume] fun y : Fin k → ℝ => ∏ j, (s j).indicator (gaussianPDFReal (m j) v) (y j) :=
    ae_of_all _ fun y => Finset.prod_nonneg fun j _ =>
      Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg _ _ t) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_fintype_prod_eq_prod (f := fun j => (s j).indicator (gaussianPDFReal (m j) v)),
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg fun t =>
      Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg _ _ t) _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_apply_eq_integral _ hv, integral_indicator (hs j)]

theorem gaussian_map_affine (a σ : ℝ) :
    (gaussianReal 0 1).map (fun t => a + σ * t) = gaussianReal a ⟨σ ^ 2, sq_nonneg _⟩ := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  have h2 := gaussianReal_map_const_add (μ := σ * 0) (v := ⟨σ ^ 2, sq_nonneg _⟩ * 1) a
  have : (fun t => a + σ * t) = (fun t => a + t) ∘ (fun t => σ * t) := rfl
  rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_mul σ), h1, h2]
  congr 1
  · ring
  · ext; simp

theorem pi_gaussian_shift {k : ℕ} (x : Fin k → ℝ) (σ : ℝ) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 1).map (fun z => x + σ • z) =
      Measure.pi fun j => gaussianReal (x j) ⟨σ ^ 2, sq_nonneg _⟩ := by
  have hm : Measurable fun z : Fin k → ℝ => x + σ • z := by fun_prop
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin k → ℝ => x + σ • z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j => (fun t => x j + σ * t) ⁻¹' s j := by
    ext z; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← gaussian_map_affine, Measure.map_apply (by fun_prop) (hs j)]
section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {k : ℕ}

/-- The signed smoothed density. -/
def smDens (ρ : Ω → ℝ) (X : Ω → Fin k → ℝ) (v : ℝ≥0) (y : Fin k → ℝ) : ℝ :=
  ∫ x, ρ x * ∏ j, gaussianPDFReal (X x j) v (y j) ∂P
theorem prod_pdf_integral (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : Fin k → ℝ, ∏ j, gaussianPDFReal (m j) v (y j) = 1 := by
  rw [integral_fintype_prod_eq_prod (f := fun j t => gaussianPDFReal (m j) v t)]
  exact Finset.prod_eq_one fun j _ => integral_gaussianPDFReal_eq_one _ hv

theorem smDens_kernel_measurable (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ)
    (hX : Measurable X) (v : ℝ≥0) :
    Measurable fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j) := by
  refine (hρ.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ => ?_)
  have hy : Measurable fun p : Ω × (Fin k → ℝ) => p.2 j := (measurable_pi_apply j).comp measurable_snd
  have hXj : Measurable fun p : Ω × (Fin k → ℝ) => X p.1 j :=
    (measurable_pi_apply j).comp (hX.comp measurable_fst)
  simp only [gaussianPDFReal]
  exact ((((hy.sub hXj).pow_const 2).neg.div_const _).exp.const_mul _)

theorem smDens_kernel_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j))
      (P.prod volume) := by
  rw [integrable_prod_iff (smDens_kernel_measurable ρ hρ X hX v).aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun x => ?_
    show Integrable (fun y : Fin k → ℝ => ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)) volume
    exact (Integrable.fintype_prod (f := fun j t => gaussianPDFReal (X x j) v t)
      fun j => integrable_gaussianPDFReal _ _).const_mul _
  · show Integrable (fun x => ∫ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖) P
    have e : ∀ x, ∫ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖ = |ρ x| := fun x => by
      have : ∀ y : Fin k → ℝ, ‖ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)‖ =
          |ρ x| * ∏ j, gaussianPDFReal (X x j) v (y j) := fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
          gaussianPDFReal_nonneg _ _ _)]
      simp_rw [this]
      rw [integral_const_mul, prod_pdf_integral _ hv, mul_one]
    simp_rw [e]
    exact hρi.abs

theorem smDens_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (smDens P ρ X v) := by
  exact (smDens_kernel_integrable P ρ hρ hρi X hX hv).integral_prod_right
theorem pi_gaussian_real (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun j => gaussianReal (m j) v).real S =
      ∫ y in S, ∏ j, gaussianPDFReal (m j) v (y j) := by
  have hint : Integrable (fun y : Fin k → ℝ => ∏ j, gaussianPDFReal (m j) v (y j)) :=
    Integrable.fintype_prod (f := fun j t => gaussianPDFReal (m j) v t)
      fun j => integrable_gaussianPDFReal _ _
  rw [pi_gaussian_density m hv, measureReal_def, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun y => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun y _ =>
      Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)]

/-- **Set integrals of the signed smoothed density.** -/
theorem smDens_setIntegral (ρ : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    ∫ y in S, smDens P ρ X v y =
      ∫ x, ρ x * (Measure.pi fun j => gaussianReal (X x j) v).real S ∂P := by
  have hK := smDens_kernel_integrable P ρ hρ hρi X hX hv
  set F : Ω → (Fin k → ℝ) → ℝ := fun x y => S.indicator (fun y =>
    ρ x * ∏ j, gaussianPDFReal (X x j) v (y j)) y
  have hF : Integrable (Function.uncurry F) (P.prod volume) := by
    refine hK.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hm := smDens_kernel_measurable ρ hρ X hX v
      have : Function.uncurry F = (S.indicator fun _ => (1:ℝ)) ∘ Prod.snd *
          fun p : Ω × (Fin k → ℝ) => ρ p.1 * ∏ j, gaussianPDFReal (X p.1 j) v (p.2 j) := by
        funext p; simp only [Function.uncurry, F, Pi.mul_apply, Function.comp_apply]
        by_cases h : p.2 ∈ S <;> simp [Set.indicator, h]
      rw [this]
      exact (((measurable_const.indicator hS).comp measurable_snd).mul hm).aestronglyMeasurable
    · simp only [Function.uncurry, F]
      by_cases h : p.2 ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_not_mem h, norm_zero]; exact norm_nonneg _
  rw [← integral_indicator hS]
  have hL : S.indicator (smDens P ρ X v) = fun y => ∫ x, F x y ∂P := by
    funext y; unfold smDens
    by_cases h : y ∈ S
    · simp only [F, Set.indicator_of_mem h]
    · simp only [F, Set.indicator_of_not_mem h, integral_zero]
  rw [hL, ← integral_integral_swap hF]
  congr 1; funext x
  simp only [F]
  rw [integral_indicator hS, integral_const_mul, pi_gaussian_real _ hv hS]

end
#print axioms smDens_setIntegral
end Section811
end OrdinaryWildThreeHalves
