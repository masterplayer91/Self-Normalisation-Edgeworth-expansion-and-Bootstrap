/-
  §8.12–8.13, the deletion cost: removing the omitted columns from the maximum changes the
  fitted CDF by at most the summed exceedance probabilities of the omitted columns
  (`deletion_le`). This supplies the `deletion` field of `InnerIngredients` with
  `E₂ w = Σ_{j omitted} P_{w'}(s < column (resample (resample x w) w') j)`.
-/
import SelfNormalized.Section812Cancel

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- **Deletion cost.** -/
theorem deletion_le {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (c : ℝ) (y : Rows n p)
    (s : ℝ) :
    |retainedFitCDF ν c y s - fitCDF ν y s| ≤
      ∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
        (sample ν n).real {w | s < column (resample y w) j} := by
  classical
  set μ := (sample ν n : Measure (Vec n))
  set A := {w : Vec n | ∀ j : Fin p, y ∉ omittedColumn c j → column (resample y w) j ≤ s}
  set B := {w : Vec n | score (resample y w) ≤ s}
  set U := ⋃ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
    {w : Vec n | s < column (resample y w) j}
  have hBA : B ⊆ A := fun w hw j _ => by
    simp only [B, Set.mem_setOf_eq, score, Finset.sup'_le_iff] at hw
    exact hw j (Finset.mem_univ j)
  have hAB : A ⊆ B ∪ U := by
    intro w hw
    by_cases h : ∀ j, column (resample y w) j ≤ s
    · left; simp only [B, Set.mem_setOf_eq, score, Finset.sup'_le_iff]
      exact fun j _ => h j
    · right
      push_neg at h
      obtain ⟨j, hj⟩ := h
      have hom : y ∈ omittedColumn c j :=
        by_contra fun hc => absurd (hw j hc) (not_le.mpr hj)
      simp only [U, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_keep, not_not]
      exact ⟨j, hom, hj⟩
  have h1 : μ.real B ≤ μ.real A := measureReal_mono hBA
  have h2 : μ.real A ≤ μ.real B + μ.real U :=
    (measureReal_mono hAB).trans (measureReal_union_le _ _)
  have h3 : μ.real U ≤ _ := measureReal_biUnion_finset_le _ _
  have e1 : retainedFitCDF ν c y s = μ.real A := rfl
  have e2 : fitCDF ν y s = μ.real B := rfl
  rw [e1, e2, abs_of_nonneg (by linarith)]
  linarith

/-- Markov's inequality for the random crossing width. -/
theorem width_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Ω → ℝ} (hW0 : ∀ ω, 0 ≤ W ω) (hW : Integrable W μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ < W ω} ≤ (∫ ω, W ω ∂μ) / δ := by
  rw [le_div_iff₀ hδ, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hW0) hW δ)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : δ < W ω) => (le_of_lt hω : δ ≤ W ω)) hδ.le

/-- **Crossing cost with a random width.** The band of random half-width `W` around `t` costs
the Gaussian band of half-width `δ`, twice the expansion error at the two band ends, and
`E W / δ` by Markov. -/
theorem crossing_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X W : Ω → ℝ) (hX : Measurable X) (hW0 : ∀ ω, 0 ≤ W ω) (hW : Integrable W μ) {p : ℕ}
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c₁ c₂ : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - (gaussianMaxCDF A (t + δ) + c₁)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₂)| ≤ e) :
    μ.real {ω | |X ω - t| ≤ W ω} ≤
      (|gt lam Bm t| + K * R) * (3 * δ) + 2 * (e + |c₁ - c₂|) + (∫ ω, W ω ∂μ) / δ :=
  (crossing_term_le μ X W hX A Bm hl hcov hK hD hδ hR h1 h2).trans
    (add_le_add_left (width_markov μ hW0 hW hδ) _)

end Section811
end OrdinaryWildThreeHalves
