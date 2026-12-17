/-
  Glue for the (W5) fields of `InnerLevelData` / `OuterLevelData`.

  `fit_rank_of_retained`: a two-point rank expansion of the *retained* fitted CDF (Lemma 8.11.2
  after the Bonferroni step, `retained_fitted_relative`) plus the column-deletion error
  `|retainedFitCDF - fitCDF|` (Theorem 4.1's deletion bounds) inverts, by `w5_quantile`, to a
  quantile expansion of the actual `fitCDF`.

  `InnerLevelData.ofExpansion` / `OuterLevelData.ofExpansion`: the level data built from these
  expansions, with `w₁ = 2E₁/f₀` (Fourier comparison) and `w₂ = 2E₂/f₀` (deletion).
-/
import SelfNormalized.Section813Wiring
import SelfNormalized.Section811Compare

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace DoubleWild

variable {n p : ℕ}

/-- Two-point retained expansion + deletion error ⇒ (W5) for the actual fitted quantile. -/
theorem fit_rank_of_retained [NeZero p] (ν : ProbabilityMeasure ℝ) (y : Rows n p) (c : ℝ)
    {G : ℝ → ℝ} {b t h E₁ E₂ f₀ : ℝ} (hE : 0 < E₁ + E₂) (hf : 0 < f₀) (hGt : G t = b)
    (slopeR : G t + f₀ * (2 * (E₁ + E₂) / f₀) ≤ G (t + 2 * (E₁ + E₂) / f₀))
    (slopeL : G (t - 2 * (E₁ + E₂) / f₀) ≤ G t - f₀ * (2 * (E₁ + E₂) / f₀))
    (retained : ∀ s ∈ ({t - h + 2 * (E₁ + E₂) / f₀, t - h - 2 * (E₁ + E₂) / f₀} : Set ℝ),
      |retainedFitCDF ν c y s - G (s + h)| ≤ E₁)
    (deletion : ∀ s ∈ ({t - h + 2 * (E₁ + E₂) / f₀, t - h - 2 * (E₁ + E₂) / f₀} : Set ℝ),
      |retainedFitCDF ν c y s - fitCDF ν y s| ≤ E₂) :
    |quantile (fitCDF ν y) b - (t - h)| ≤ 2 * (E₁ + E₂) / f₀ := by
  have two : ∀ s ∈ ({t - h + 2 * (E₁ + E₂) / f₀, t - h - 2 * (E₁ + E₂) / f₀} : Set ℝ),
      |fitCDF ν y s - G (s + h)| ≤ E₁ + E₂ := by
    intro s hs
    calc |fitCDF ν y s - G (s + h)| ≤ |fitCDF ν y s - retainedFitCDF ν c y s| +
          |retainedFitCDF ν c y s - G (s + h)| := abs_sub_le _ _ _
      _ ≤ E₂ + E₁ := add_le_add (by rw [abs_sub_comm]; exact deletion s hs) (retained s hs)
      _ = E₁ + E₂ := by ring
  exact w5_quantile (fitCDF_mono ν y) hE hf hGt slopeR slopeL
    (two _ (Or.inl rfl)) (two _ (Or.inr rfl))

/-- **Inner level data from the expansions.** -/
def InnerLevelData.ofExpansion [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (b α v t c f₀ e : ℝ) (G : ℝ → ℝ) (h E₁ E₂ : Vec n → ℝ) (bad : Set (Vec n))
    (hf : 0 < f₀) (hGt : G t = b)
    (hE : ∀ w ∉ bad, 0 < E₁ w + E₂ w)
    (slopeR : ∀ w ∉ bad, G t + f₀ * (2 * (E₁ w + E₂ w) / f₀) ≤ G (t + 2 * (E₁ w + E₂ w) / f₀))
    (slopeL : ∀ w ∉ bad, G (t - 2 * (E₁ w + E₂ w) / f₀) ≤ G t - f₀ * (2 * (E₁ w + E₂ w) / f₀))
    (retained : ∀ w ∉ bad, ∀ s ∈ ({t - h w + 2 * (E₁ w + E₂ w) / f₀,
        t - h w - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
      |retainedFitCDF ν c (resample x w) s - G (s + h w)| ≤ E₁ w)
    (deletion : ∀ w ∉ bad, ∀ s ∈ ({t - h w + 2 * (E₁ w + E₂ w) / f₀,
        t - h w - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
      |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ w)
    (moved : |(sample ν n).real {w | score (resample x w) + h w ≤ t} - α| ≤ e)
    (crossing : e + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * (2 * E₁ w / f₀)} +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * (2 * E₂ w / f₀)} ≤ v) :
    InnerLevelData ν x b α v where
  t := t
  h := h
  ρ := fun w => 2 * (E₁ w + E₂ w) / f₀
  w₁ := fun w => 2 * E₁ w / f₀
  w₂ := fun w => 2 * E₂ w / f₀
  bad := bad
  e := e
  inner_rank := fun w hw => fit_rank_of_retained ν (resample x w) c (hE w hw) hf hGt
    (slopeR w hw) (slopeL w hw) (retained w hw) (deletion w hw)
  width := fun w _ => le_of_eq (by ring)
  inner_moved := moved
  crossing := crossing

/-- **Outer level data from the expansions.** -/
def OuterLevelData.ofExpansion [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (β : Rows n p → ℝ) (a e s c f₀ : ℝ) (G : Rows n p → ℝ → ℝ)
    (H E₁ E₂ : Rows n p → ℝ) (bad : Set (Rows n p)) (hf : 0 < f₀)
    (hGt : ∀ x ∉ bad, G x s = β x)
    (hE : ∀ x ∉ bad, 0 < E₁ x + E₂ x)
    (slopeR : ∀ x ∉ bad, G x s + f₀ * (2 * (E₁ x + E₂ x) / f₀) ≤ G x (s + 2 * (E₁ x + E₂ x) / f₀))
    (slopeL : ∀ x ∉ bad, G x (s - 2 * (E₁ x + E₂ x) / f₀) ≤ G x s - f₀ * (2 * (E₁ x + E₂ x) / f₀))
    (retained : ∀ x ∉ bad, ∀ u ∈ ({s - H x + 2 * (E₁ x + E₂ x) / f₀,
        s - H x - 2 * (E₁ x + E₂ x) / f₀} : Set ℝ),
      |retainedFitCDF ν c x u - G x (u + H x)| ≤ E₁ x)
    (deletion : ∀ x ∉ bad, ∀ u ∈ ({s - H x + 2 * (E₁ x + E₂ x) / f₀,
        s - H x - 2 * (E₁ x + E₂ x) / f₀} : Set ℝ),
      |retainedFitCDF ν c x u - fitCDF ν x u| ≤ E₂ x)
    (moved : |(sample P n).real {x | score x + H x ≤ s} - a| ≤ e)
    (crossing : (sample P n).real bad +
      (sample P n).real {x | |score x + H x - s| ≤ 2 * (2 * E₁ x / f₀)} +
      (sample P n).real {x | |score x + H x - s| ≤ 2 * (2 * E₂ x / f₀)} ≤ e) :
    OuterLevelData P ν β a e where
  s := s
  H := H
  ρ := fun x => 2 * (E₁ x + E₂ x) / f₀
  w₁ := fun x => 2 * E₁ x / f₀
  w₂ := fun x => 2 * E₂ x / f₀
  bad := bad
  outer_rank := fun x hx => fit_rank_of_retained ν x c (hE x hx) hf (hGt x hx)
    (slopeR x hx) (slopeL x hx) (retained x hx) (deletion x hx)
  width := fun x _ => le_of_eq (by ring)
  outer_moved := moved
  crossing := crossing

open RetainedSieve WildCountSupport.PopulationAssembly in
/-- **The retained fitted CDF against the signed (W6) reference.** Theorem 4.1's atoms of the
retained exceedance pattern, fed to Section 2's `projection_to_rectangle` through
`signed_projection_assembly`: relative errors on the retained intersections of order `≤ k+1`
give `|retainedFitCDF - S ∅| ≤ ρ ΣGpos + signed tail`. -/
theorem retained_signed_expansion [NeZero p] (ν : ProbabilityMeasure ℝ) (c : ℝ) (x : Rows n p)
    (t : ℝ) {k : ℕ} (hkp : k + 1 ≤ p) (S : SelfNormalized.RectangleSieve.Weights p)
    (Gpos : Finset (Fin p) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hG : ∀ J, 0 ≤ Gpos J)
    (rel : ∀ J : Finset (Fin p), J.card ≤ k + 1 →
      |maskMass (sample ν n) (keepColumns c x) (fun w : Vec n => fun j => column (resample x w) j) J t -
        SelfNormalized.RectangleSieve.intersection S J| ≤ ρ * Gpos J) :
    |retainedFitCDF ν c x t - S ∅| ≤ ρ * (∑ J : Finset (Fin p), Gpos J) +
      ∑ i ∈ Finset.Ico (k + 1) (p + 1), ∑ J ∈ (Finset.univ : Finset (Fin p)).powersetCard i,
        |SelfNormalized.RectangleSieve.intersection S J| := by
  set X : Vec n → Vec p := fun w j => column (resample x w) j
  have xm : ∀ j, Measurable (fun w => X w j) := fun j => by
    simp only [X]; unfold column resample; fun_prop
  set Q := WildCountSupport.RectangleSieve.atoms (sample ν n) (maskPattern (keepColumns c x) X t)
  have hint : ∀ J, SelfNormalized.RectangleSieve.intersection Q J =
      maskMass (sample ν n) (keepColumns c x) X J t := by
    intro J
    rw [← mask_atoms (sample ν n) (keepColumns c x) X xm J t]
    rfl
  have hempty : Q ∅ = retainedFitCDF ν c x t := by
    simp only [Q]
    rw [mask_atom_empty]
    unfold retainedFitCDF maskCDF; congr 1; ext w; simp [mem_keep, X]
  have := Section811.signed_projection_assembly hkp Q S Gpos hρ
    (fun _ => measureReal_nonneg) hG (fun J hJ => by rw [hint]; exact rel J hJ)
  rwa [hempty] at this

end DoubleWild
end OrdinaryWildThreeHalves
