/-
  The inner `crossing` field by Markov: the two crossing probabilities of `InnerIngredients`
  are bounded by `crossing_markov` at a strip width `δ`, from the moved-statistic CDF expansion
  at `t + δ` and `t − 2δ` and the means of the widths `4 E_i / f₀`.
-/
import SelfNormalized.Section812Deletion
import SelfNormalized.Section813Assembly

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- Two crossing terms by Markov. -/
theorem two_crossing_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X W₁ W₂ : Ω → ℝ) (hX : Measurable X) (h0₁ : ∀ ω, 0 ≤ W₁ ω) (hi₁ : Integrable W₁ μ)
    (h0₂ : ∀ ω, 0 ≤ W₂ ω) (hi₂ : Integrable W₂ μ) {p : ℕ}
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c₁ c₂ : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |μ.real {ω | X ω ≤ t + δ} - (gaussianMaxCDF A (t + δ) + c₁)| ≤ e)
    (h2 : |μ.real {ω | X ω ≤ t - 2 * δ} - (gaussianMaxCDF A (t - 2 * δ) + c₂)| ≤ e) :
    μ.real {ω | |X ω - t| ≤ W₁ ω} + μ.real {ω | |X ω - t| ≤ W₂ ω} ≤
      2 * ((|gt lam Bm t| + K * R) * (3 * δ) + 2 * (e + |c₁ - c₂|)) +
        ((∫ ω, W₁ ω ∂μ) + ∫ ω, W₂ ω ∂μ) / δ := by
  have a := crossing_markov μ X W₁ hX h0₁ hi₁ A Bm hl hcov hK hD hδ hR h1 h2
  have b := crossing_markov μ X W₂ hX h0₂ hi₂ A Bm hl hcov hK hD hδ hR h1 h2
  rw [add_div]; linarith

/-- **The inner `crossing` field by Markov.** With `X w = score (resample x w) + (h₀ + liftSum α β w)`
and nonnegative integrable `E₁, E₂`, the crossing sum of `InnerIngredients` is at most `v` once the
explicit Markov bound is. -/
theorem inner_crossing_field {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (h₀ f₀ : ℝ) (hf : 0 < f₀) (α β : Vec n) (E₁ E₂ : Vec n → ℝ) (bad : Set (Vec n))
    (hX : Measurable (fun w => score (resample x w) + (h₀ + liftSum α β w)))
    (h0₁ : ∀ w, 0 ≤ E₁ w) (hi₁ : Integrable E₁ (sample ν n))
    (h0₂ : ∀ w, 0 ≤ E₂ w) (hi₂ : Integrable E₂ (sample ν n))
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t δ e K R c₁ c₂ Em Edel L Pb v : ℝ}
    (hK : 0 ≤ K) (hD : DensityLip lam Bm t K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (h1 : |(sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ t + δ} -
      (gaussianMaxCDF A (t + δ) + c₁)| ≤ e)
    (h2 : |(sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ t - 2 * δ} -
      (gaussianMaxCDF A (t - 2 * δ) + c₂)| ≤ e)
    (hbad : (sample ν n).real bad ≤ Pb)
    (hv : (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + Pb +
      (2 * ((|gt lam Bm t| + K * R) * (3 * δ) + 2 * (e + |c₁ - c₂|)) +
        ((∫ w, 2 * (2 * E₁ w / f₀) ∂(sample ν n)) + ∫ w, 2 * (2 * E₂ w / f₀) ∂(sample ν n)) / δ)
        ≤ v) :
    (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₁ w / f₀)} +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₂ w / f₀)} ≤ v := by
  have hW : ∀ (E : Vec n → ℝ), (∀ w, 0 ≤ E w) → Integrable E (sample ν n) →
      (∀ w, 0 ≤ 2 * (2 * E w / f₀)) ∧ Integrable (fun w => 2 * (2 * E w / f₀)) (sample ν n) :=
    fun E h0 hi => ⟨fun w => by have := h0 w; positivity,
      ((hi.const_mul 2).div_const f₀).const_mul 2⟩
  obtain ⟨a₁, b₁⟩ := hW E₁ h0₁ hi₁
  obtain ⟨a₂, b₂⟩ := hW E₂ h0₂ hi₂
  have key := two_crossing_markov (sample ν n) _ _ _ hX a₁ b₁ a₂ b₂ A Bm hl hcov hK hD hδ hR h1 h2
  linarith

/-- The moved-statistic CDF at any level `τ`, from the full expansion at `τ − h₀` and deletion. -/
theorem moved_cdf_at {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) (h₀ τ : ℝ)
    (α β : Vec n) (S : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (C : ℝ → ℝ) {Em Edel : ℝ}
    (hfull : |maskCDF (sample ν n) S (movedCols x α β) (τ - h₀) - gaussianMaxCDF A (τ - h₀) -
      C (τ - h₀)| ≤ Em)
    (hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | τ - h₀ < movedCols x α β w j} ≤ Edel) :
    |(sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ τ} -
        (gaussianMaxCDF A (τ - h₀) + C (τ - h₀))| ≤ Em + Edel := by
  have h1 := moved_score ν x τ h₀ α β S
  calc _ = |((sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ τ} -
          maskCDF (sample ν n) S (movedCols x α β) (τ - h₀)) +
        (maskCDF (sample ν n) S (movedCols x α β) (τ - h₀) - gaussianMaxCDF A (τ - h₀) -
          C (τ - h₀))| := by congr 1; ring
    _ ≤ _ := (abs_add _ _).trans (add_le_add (h1.trans hdel) hfull)
    _ = _ := by ring

/-- **The inner `crossing` field from full expansions at the two strip edges.** The strip edges
are `t + δ` and `t − 2δ`; the Gaussian density bound is taken at `t − h₀`. -/
theorem inner_crossing_full {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (h₀ f₀ : ℝ) (hf : 0 < f₀) (α β : Vec n) (S : Finset (Fin p)) (C : ℝ → ℝ)
    (E₁ E₂ : Vec n → ℝ) (bad : Set (Vec n))
    (hX : Measurable (fun w => score (resample x w) + (h₀ + liftSum α β w)))
    (h0₁ : ∀ w, 0 ≤ E₁ w) (hi₁ : Integrable E₁ (sample ν n))
    (h0₂ : ∀ w, 0 ≤ E₂ w) (hi₂ : Integrable E₂ (sample ν n))
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2)
    {t δ K R Em Edel L Pb v Em₁ Ed₁ Em₂ Ed₂ : ℝ}
    (hK : 0 ≤ K) (hD : DensityLip lam Bm (t - h₀) K R) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (hfa : |maskCDF (sample ν n) S (movedCols x α β) (t + δ - h₀) -
      gaussianMaxCDF A (t + δ - h₀) - C (t + δ - h₀)| ≤ Em₁)
    (hda : ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | t + δ - h₀ < movedCols x α β w j} ≤ Ed₁)
    (hfb : |maskCDF (sample ν n) S (movedCols x α β) (t - 2 * δ - h₀) -
      gaussianMaxCDF A (t - 2 * δ - h₀) - C (t - 2 * δ - h₀)| ≤ Em₂)
    (hdb : ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | t - 2 * δ - h₀ < movedCols x α β w j} ≤ Ed₂)
    (hbad : (sample ν n).real bad ≤ Pb)
    (hv : (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + Pb +
      (2 * ((|gt lam Bm (t - h₀)| + K * R) * (3 * δ) +
          2 * ((Em₁ + Ed₁ + (Em₂ + Ed₂)) + |C (t + δ - h₀) - C (t - 2 * δ - h₀)|)) +
        ((∫ w, 2 * (2 * E₁ w / f₀) ∂(sample ν n)) + ∫ w, 2 * (2 * E₂ w / f₀) ∂(sample ν n)) / δ)
        ≤ v) :
    (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₁ w / f₀)} +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₂ w / f₀)} ≤ v := by
  set X : Vec n → ℝ := fun w => score (resample x w) + (h₀ + liftSum α β w) - h₀ with hXd
  have hXm : Measurable X := hX.sub measurable_const
  have ea := moved_cdf_at ν x h₀ (t + δ) α β S A C hfa hda
  have eb := moved_cdf_at ν x h₀ (t - 2 * δ) α β S A C hfb hdb
  have hev : ∀ τ, {w | X w ≤ τ - h₀} =
      {w | score (resample x w) + (h₀ + liftSum α β w) ≤ τ} := fun τ => by
    ext w; simp only [hXd, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have h1 : |(sample ν n).real {w | X w ≤ t - h₀ + δ} -
      (gaussianMaxCDF A (t - h₀ + δ) + C (t + δ - h₀))| ≤ (Em₁ + Ed₁ + (Em₂ + Ed₂)) := by
    rw [show t - h₀ + δ = t + δ - h₀ by ring, hev]
    have := abs_nonneg (Em₂ + Ed₂); have := abs_nonneg (Em₁+Ed₁)
    have h2' : 0 ≤ Em₂ + Ed₂ := (abs_nonneg _).trans eb
    linarith
  have h2 : |(sample ν n).real {w | X w ≤ t - h₀ - 2 * δ} -
      (gaussianMaxCDF A (t - h₀ - 2 * δ) + C (t - 2 * δ - h₀))| ≤ (Em₁ + Ed₁ + (Em₂ + Ed₂)) := by
    rw [show t - h₀ - 2 * δ = t - 2 * δ - h₀ by ring, hev]
    have h1' : 0 ≤ Em₁ + Ed₁ := (abs_nonneg _).trans ea
    linarith
  have hW : ∀ (E : Vec n → ℝ), (∀ w, 0 ≤ E w) → Integrable E (sample ν n) →
      (∀ w, 0 ≤ 2 * (2 * E w / f₀)) ∧ Integrable (fun w => 2 * (2 * E w / f₀)) (sample ν n) :=
    fun E h0 hi => ⟨fun w => by have := h0 w; positivity,
      ((hi.const_mul 2).div_const f₀).const_mul 2⟩
  obtain ⟨a₁, b₁⟩ := hW E₁ h0₁ hi₁
  obtain ⟨a₂, b₂⟩ := hW E₂ h0₂ hi₂
  have key := two_crossing_markov (sample ν n) X _ _ hXm a₁ b₁ a₂ b₂ A Bm hl hcov hK hD hδ hR h1 h2
  have hs : ∀ (W : Vec n → ℝ), {w | |X w - (t - h₀)| ≤ W w} =
      {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤ W w} := fun W => by
    ext w; simp only [hXd, Set.mem_setOf_eq]
    rw [show score (resample x w) + (h₀ + liftSum α β w) - h₀ - (t - h₀) =
      score (resample x w) + (h₀ + liftSum α β w) - t by ring]
  rw [hs, hs] at key
  linarith

end Section811
end OrdinaryWildThreeHalves
