/-
  §8.12–8.13, crossing costs from CDF expansions. If the CDF of a statistic `X` is within `e` of a
  function `F` at the two points `t + δ` and `t - 2δ`, and `F` rises by at most `3Kδ` between them,
  then `P(|X - t| ≤ δ) ≤ 3Kδ + 2e` (`band_le`). A random width `W` is reduced to a fixed one by
  `P(|X - t| ≤ W) ≤ P(|X - t| ≤ δ) + P(δ < W)` (`band_random_le`). With `F = G_A` and the local
  Lipschitz bound of `G_A` this bounds the crossing fields of the level data (`gauss_band_le`).
-/
import SelfNormalized.Section812OuterLift

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem band_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (F : ℝ → ℝ) {t δ e K : ℝ} (hδ : 0 < δ)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - F (t + δ)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - F (t - 2 * δ)| ≤ e)
    (hF : F (t + δ) - F (t - 2 * δ) ≤ K * (3 * δ)) :
    μ.real {ω | |X ω - t| ≤ δ} ≤ K * (3 * δ) + 2 * e := by
  have hsub : {ω | |X ω - t| ≤ δ} ⊆ {ω | X ω ≤ t + δ} \ {ω | X ω ≤ t - 2 * δ} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, abs_le] at hω
    refine ⟨by simp only [Set.mem_setOf_eq]; linarith, ?_⟩
    simp only [Set.mem_setOf_eq, not_le]
    linarith
  have hs2 : {ω | X ω ≤ t - 2 * δ} ⊆ {ω | X ω ≤ t + δ} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢; linarith
  have hm : MeasurableSet {ω | X ω ≤ t - 2 * δ} := measurableSet_le hX measurable_const
  have := measureReal_mono hsub (μ := μ)
  rw [measureReal_diff hs2 hm] at this
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem band_random_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X W : Ω → ℝ) (t δ : ℝ) :
    μ.real {ω | |X ω - t| ≤ W ω} ≤ μ.real {ω | |X ω - t| ≤ δ} + μ.real {ω | δ < W ω} := by
  refine (measureReal_mono (fun ω hω => ?_)).trans (measureReal_union_le _ _)
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_cases h : W ω ≤ δ
  · exact Or.inl (hω.trans h)
  · exact Or.inr (not_le.mp h)

/-- **Band bound against the Gaussian max CDF.** With `F = G_A` near `t`, the rise is controlled
by the local Lipschitz bound from `DensityLip`. -/
theorem gauss_band_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - (gaussianMaxCDF A (t + δ) + c)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c)| ≤ e) :
    μ.real {ω | |X ω - t| ≤ δ} ≤ (|gt lam Bm t| + K * R) * (3 * δ) + 2 * e := by
  refine band_le μ X hX (fun s => gaussianMaxCDF A s + c) hδ h1 h2 ?_
  have hl1 : |t + δ - t| ≤ R := by rw [add_sub_cancel_left, abs_of_nonneg hδ.le]; linarith
  have hl2 : |t - 2 * δ - t| ≤ R := by
    rw [show t - 2 * δ - t = -(2 * δ) by ring, abs_neg, abs_of_nonneg (by linarith)]; exact hR
  have := gauss_local_lip A Bm hl hcov hK hD hl1 hl2
  have hd : |t + δ - (t - 2 * δ)| = 3 * δ := by
    rw [show t + δ - (t - 2 * δ) = 3 * δ by ring, abs_of_nonneg (by linarith)]
  rw [hd] at this
  have := le_abs_self (gaussianMaxCDF A (t + δ) - gaussianMaxCDF A (t - 2 * δ))
  simp only
  linarith

/-- As `gauss_band_le`, with different constant terms at the two points. -/
theorem gauss_band_le' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c₁ c₂ : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - (gaussianMaxCDF A (t + δ) + c₁)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₂)| ≤ e) :
    μ.real {ω | |X ω - t| ≤ δ} ≤
      (|gt lam Bm t| + K * R) * (3 * δ) + 2 * (e + |c₁ - c₂|) := by
  refine gauss_band_le μ X hX A Bm hl hcov (c := c₁) hK hD hδ hR
    (h1.trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
  calc |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₁)|
      = |(μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₂)) + (c₂ - c₁)| := by
        ring_nf
    _ ≤ e + |c₁ - c₂| := (abs_add _ _).trans (add_le_add h2 (by rw [abs_sub_comm]))

/-- **One crossing term.** For a random width `W`, the crossing probability is bounded by the band
at a fixed `δ` (from expansions at `t + δ` and `t - 2δ`) plus the probability that `W > δ`. -/
theorem crossing_term_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X W : Ω → ℝ) (hX : Measurable X) {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c₁ c₂ : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - (gaussianMaxCDF A (t + δ) + c₁)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₂)| ≤ e) :
    μ.real {ω | |X ω - t| ≤ W ω} ≤
      (|gt lam Bm t| + K * R) * (3 * δ) + 2 * (e + |c₁ - c₂|) + μ.real {ω | δ < W ω} :=
  (band_random_le μ X W t δ).trans
    (add_le_add_right (gauss_band_le' μ X hX A Bm hl hcov hK hD hδ hR h1 h2) _)

theorem movedStat_measurable {n p : ℕ} [NeZero p] (x : Rows n p) (h₀ : ℝ) (α β : Vec n) :
    Measurable fun w : Vec n => score (resample x w) + (h₀ + liftSum α β w) := by
  have hr : Measurable fun w : Vec n => resample x w := by
    unfold resample; fun_prop
  exact (score_measurable.comp hr).add (measurable_const.add (liftSum_measurable α β))

end Section811
end OrdinaryWildThreeHalves
