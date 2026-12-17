/-
  Regularity of the population Gaussian maximum at central levels.

  NAMED INPUT `GaussMaxRegular` (cited: manuscript §8.10 regularity of `G`, from the Gaussian
  derivative bound [18, Lemma D.4] for the curvature, and the union bound, Mills' inequalities,
  Gaussian Hölder [40] and log-concavity of the Gaussian CDF for the lower slope): for a population
  correlation factor `A` (unit diagonal, `κI ⪯ AAᵀ ⪯ KI`) and a central level `t`, the CDF of the
  maximum rises at rate at least `c₁` on both sides over a window `r₀`, and its density is
  `C₂ (1 + log p)`-Lipschitz.

  Proved here: continuity of the Gaussian maximum CDF (through the smoothed representation), exact
  quantiles at levels in `(0, 1)`, and the slope/curvature fields of the inner data from the input.
-/
import SelfNormalized.Section814BlockD4

open Real MeasureTheory ProbabilityTheory Set Finset Filter Topology

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- **Named input (Gaussian maximum regularity at central levels).** -/
def GaussMaxRegular (κ K η c₁ C₂ r₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p] (A Bm : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ), PopFactor κ K A Bm lam →
    (∀ j, ∑ l, A j l ^ 2 = 1) → ∀ t, η / 2 ≤ gaussianMaxCDF A t → gaussianMaxCDF A t ≤ 1 - η / 2 →
      (∀ δ, 0 ≤ δ → δ ≤ r₀ →
        gaussianMaxCDF A t + c₁ * δ ≤ gaussianMaxCDF A (t + δ) ∧
        gaussianMaxCDF A (t - δ) ≤ gaussianMaxCDF A t - c₁ * δ) ∧
      ∀ R, DensityLip lam Bm t (C₂ * (1 + Real.log p)) R

theorem gaussMaxCDF_continuous {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) :
    Continuous (gaussianMaxCDF A) := by
  rw [gaussMax_eq_Gt A Bm hl hcov]
  exact continuous_iff_continuousAt.2 fun s => (Gt_hasDeriv hl Bm s).continuousAt

/-- **Exact quantiles.** -/
theorem gaussMax_quantile_eq {p : ℕ} [NeZero p] (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ}
    (hl : 0 < lam) (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    gaussianMaxCDF A (quantile (gaussianMaxCDF A) b) = b := by
  obtain ⟨h1, h2⟩ := gaussian_central_threshold A hb0 hb1
  set q := quantile (gaussianMaxCDF A) b
  refine le_antisymm ?_ h1
  have hc := (gaussMaxCDF_continuous A Bm hl hcov).continuousAt (x := q)
  refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio q))) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < q)
  by_contra h
  exact absurd (h2 s (le_of_not_le h)) (not_le.2 hs)

/-- **Slope fields from the named input.** -/
theorem slopes_of_reg {κ K η c₁ C₂ r₀ : ℝ} (H : GaussMaxRegular κ K η c₁ C₂ r₀) {p : ℕ} [NeZero p]
    {A Bm : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} (hP : PopFactor κ K A Bm lam)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1) {t : ℝ} (ht1 : η / 2 ≤ gaussianMaxCDF A t)
    (ht2 : gaussianMaxCDF A t ≤ 1 - η / 2) {f₀ δ : ℝ} (hf : f₀ ≤ c₁) (hδ0 : 0 ≤ δ) (hδ : δ ≤ r₀) :
    gaussianMaxCDF A t + f₀ * δ ≤ gaussianMaxCDF A (t + δ) ∧
      gaussianMaxCDF A (t - δ) ≤ gaussianMaxCDF A t - f₀ * δ := by
  obtain ⟨h1, h2⟩ := (H p A Bm lam hP hunit t ht1 ht2).1 δ hδ0 hδ
  have : f₀ * δ ≤ c₁ * δ := mul_le_mul_of_nonneg_right hf hδ0
  constructor <;> linarith

theorem densityLip_of_reg {κ K η c₁ C₂ r₀ : ℝ} (H : GaussMaxRegular κ K η c₁ C₂ r₀) {p : ℕ}
    [NeZero p] {A Bm : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} (hP : PopFactor κ K A Bm lam)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1) {t : ℝ} (ht1 : η / 2 ≤ gaussianMaxCDF A t)
    (ht2 : gaussianMaxCDF A t ≤ 1 - η / 2) (R : ℝ) :
    DensityLip lam Bm t (C₂ * (1 + Real.log p)) R :=
  (H p A Bm lam hP hunit t ht1 ht2).2 R

end Section811
end OrdinaryWildThreeHalves
