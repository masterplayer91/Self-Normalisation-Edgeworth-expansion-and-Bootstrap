/-
  §8.11, explicit densities for Gaussian smoothing.
  * `pi_gaussian_density`: `⊗ⱼ N(mⱼ, v) = λ.withDensity (Πⱼ φ_{mⱼ,v}(yⱼ))` on `Fin k → ℝ`;
  * `pi_gaussian_shift`: the law of `x + σZ`, `Z ~ N(0, I)`, is `⊗ⱼ N(xⱼ, σ²)`;
  * `smoothing_density`: for any finite measure `μ` of `X`, the law of `X + σZ` (independent `Z`)
    has the density `y ↦ ∫⁻ Πⱼ φ_{xⱼ,σ²}(yⱼ) dμ(x)`.
  This discharges the density hypothesis `hdens` of `smoothed_transform_identity` (after the
  Euclidean identification) for both the lifted vector and the Edgeworth comparison measure.
-/
import SelfNormalized.Section811EdgeworthVector

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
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

/-- **Density of a Gaussian-smoothed law.** -/
theorem smoothing_density {k : ℕ} (μ : Measure (Fin k → ℝ)) [SFinite μ] {σ : ℝ} (hσ : σ ≠ 0) :
    (μ.prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)).map (fun p => p.1 + σ • p.2) =
      volume.withDensity (fun y => ∫⁻ x, ENNReal.ofReal
        (∏ j, gaussianPDFReal (x j) ⟨σ ^ 2, sq_nonneg _⟩ (y j)) ∂μ) := by
  have hv : (⟨σ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h; apply hσ; have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h; simpa using this
  have hm : Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => p.1 + σ • p.2 := by fun_prop
  set F : (Fin k → ℝ) → (Fin k → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (∏ j, gaussianPDFReal (x j) ⟨σ ^ 2, sq_nonneg _⟩ (y j))
  have Fm : Measurable (Function.uncurry F) := by
    simp only [F, gaussianPDFReal]
    fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), withDensity_apply _ hS]
  have inner : ∀ x : Fin k → ℝ, (Measure.pi fun _ : Fin k => gaussianReal 0 1)
      (Prod.mk x ⁻¹' ((fun p : (Fin k → ℝ) × (Fin k → ℝ) => p.1 + σ • p.2) ⁻¹' S)) =
      ∫⁻ y in S, F x y := fun x => by
    have : Prod.mk x ⁻¹' ((fun p : (Fin k → ℝ) × (Fin k → ℝ) => p.1 + σ • p.2) ⁻¹' S) =
        (fun z : Fin k → ℝ => x + σ • z) ⁻¹' S := rfl
    rw [this, ← Measure.map_apply (by fun_prop) hS, pi_gaussian_shift, pi_gaussian_density _ hv,
      withDensity_apply _ hS]
  simp_rw [inner]
  exact lintegral_lintegral_swap (Fm.aemeasurable)

end Section811
end OrdinaryWildThreeHalves
