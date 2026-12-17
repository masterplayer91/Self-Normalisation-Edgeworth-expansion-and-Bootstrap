/-
  §8.12 → §8.13 glue at the inner level: the moved probability from `moved_full`,
  `moved_score` and `moved_shift_back` (`moved_of_full`), the retained expansion at the linear
  shift `h(w) = h₀ + liftSum α β w` from `inner_shifted` and the (W3) linearization
  (`retained_of_inner`), and the resulting `InnerLevelData` with signed shift
  `c = C''(t) - h₀ g(t)` (`innerLevelOf`).
-/
import SelfNormalized.Section812MovedFull
import SelfNormalized.Section812Glue

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- Local Lipschitz bound of the Gaussian max CDF near `t` from `DensityLip`. -/
theorem gauss_local_lip {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t K R : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) {a b : ℝ} (ha : |a - t| ≤ R) (hb : |b - t| ≤ R) :
    |gaussianMaxCDF A a - gaussianMaxCDF A b| ≤ (|gt lam Bm t| + K * R) * |a - b| := by
  rw [gaussMax_eq_Gt A Bm hl hcov]
  have ha' : a ∈ Set.Icc (t - R) (t + R) := by
    rw [abs_le] at ha; exact ⟨by linarith, by linarith⟩
  have hb' : b ∈ Set.Icc (t - R) (t + R) := by
    rw [abs_le] at hb; exact ⟨by linarith, by linarith⟩
  have hbd : ∀ x ∈ Set.uIcc b a, ‖gt lam Bm x‖ ≤ |gt lam Bm t| + K * R := fun x hx => by
    have hx' := Set.uIcc_subset_Icc hb' ha' hx
    have hxt : |x - t| ≤ R := by rw [abs_le]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    rw [Real.norm_eq_abs]
    calc |gt lam Bm x| = |gt lam Bm t + (gt lam Bm x - gt lam Bm t)| := by ring_nf
      _ ≤ |gt lam Bm t| + |gt lam Bm x - gt lam Bm t| := abs_add _ _
      _ ≤ |gt lam Bm t| + K * |x - t| := add_le_add_left (hD x hxt) _
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hxt hK) _
  have := (convex_uIcc b a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Gt lam Bm) (fun x _ => (Gt_hasDeriv hl Bm x).hasDerivWithinAt) hbd
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- **Retained expansion at the linear shift.** `inner_shifted` gives the expansion at the shift
`C(t)/g(t)`; the (W3) linearization `|C(t)/g(t) - h| ≤ lin` moves it to `h`. -/
theorem retained_of_inner {p : ℕ} (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t K R : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) {Rs s Cg h E lin : ℝ}
    (hinner : |Rs - gaussianMaxCDF A (s + Cg)| ≤ E) (hW3 : |Cg - h| ≤ lin)
    (h1 : |s + Cg - t| ≤ R) (h2 : |s + h - t| ≤ R) :
    |Rs - gaussianMaxCDF A (s + h)| ≤ E + (|gt lam Bm t| + K * R) * lin := by
  have hl' := gauss_local_lip A Bm hl hcov hK hD h1 h2
  have : |s + Cg - (s + h)| = |Cg - h| := by ring_nf
  rw [this] at hl'
  calc |Rs - gaussianMaxCDF A (s + h)|
      = |(Rs - gaussianMaxCDF A (s + Cg)) + (gaussianMaxCDF A (s + Cg) - gaussianMaxCDF A (s + h))| := by
        ring_nf
    _ ≤ E + (|gt lam Bm t| + K * R) * |Cg - h| := (abs_add _ _).trans (add_le_add hinner hl')
    _ ≤ _ := by
        have hR0 : 0 ≤ R := (abs_nonneg _).trans h1
        exact add_le_add_left (mul_le_mul_of_nonneg_left hW3
          (add_nonneg (abs_nonneg _) (mul_nonneg hK hR0))) _

/-- **The moved probability at level `b`.** -/
theorem moved_of_full {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {b t h₀ K R L Em Edel : ℝ}
    (α β : Vec n) (S : Finset (Fin p)) (hK : 0 ≤ K) (hD : DensityLip lam Bm t K R)
    (hR : |h₀| ≤ R) (hGt : gaussianMaxCDF A t = b) (C : ℝ → ℝ)
    (hfull : |maskCDF (sample ν n) S (movedCols x α β) (t - h₀) - gaussianMaxCDF A (t - h₀) -
      C (t - h₀)| ≤ Em)
    (hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | t - h₀ < movedCols x α β w j} ≤ Edel)
    (hC : |C (t - h₀) - C t| ≤ L * |h₀|) :
    |(sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ t} -
        (b + (C t - h₀ * gt lam Bm t))| ≤ Em + Edel + K * h₀ ^ 2 + L * |h₀| := by
  have h1 := moved_score ν x t h₀ α β S
  have h2 := moved_shift_back A Bm hl hcov hK hD hR C hfull hC
  rw [hGt] at h2
  calc _ = |((sample ν n).real {w | score (resample x w) + (h₀ + liftSum α β w) ≤ t} -
          maskCDF (sample ν n) S (movedCols x α β) (t - h₀)) +
        (maskCDF (sample ν n) S (movedCols x α β) (t - h₀) - (b - h₀ * gt lam Bm t + C t))| := by
        congr 1; ring
    _ ≤ _ := (abs_add _ _).trans (add_le_add (h1.trans hdel) h2)
    _ = _ := by ring

/-- **Inner level data from the full-dimension expansions.** The shift is the row sum
`h(w) = h₀ + liftSum α β w`; the level moves to `b + (C''(t) - h₀ g(t))`. The `retained` input is
the output of `inner_shifted` + `retained_of_inner` (with (W3)); `deletion` is Theorem 4.1's
deletion bound; `crossing` collects the crossing and exceptional costs. -/
def innerLevelOf {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (b v t c f₀ h₀ K R L Em Edel : ℝ) (α β : Vec n) (S : Finset (Fin p))
    (E₁ E₂ : Vec n → ℝ) (bad : Set (Vec n)) (C : ℝ → ℝ)
    (hK : 0 ≤ K) (hD : DensityLip lam Bm t K R) (hR : |h₀| ≤ R)
    (hf : 0 < f₀) (hGt : gaussianMaxCDF A t = b)
    (hE : ∀ w ∉ bad, 0 < E₁ w + E₂ w)
    (slopeR : ∀ w ∉ bad, gaussianMaxCDF A t + f₀ * (2 * (E₁ w + E₂ w) / f₀) ≤
      gaussianMaxCDF A (t + 2 * (E₁ w + E₂ w) / f₀))
    (slopeL : ∀ w ∉ bad, gaussianMaxCDF A (t - 2 * (E₁ w + E₂ w) / f₀) ≤
      gaussianMaxCDF A t - f₀ * (2 * (E₁ w + E₂ w) / f₀))
    (retained : ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + liftSum α β w) + 2 * (E₁ w + E₂ w) / f₀,
        t - (h₀ + liftSum α β w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
      |retainedFitCDF ν c (resample x w) s - gaussianMaxCDF A (s + (h₀ + liftSum α β w))| ≤ E₁ w)
    (deletion : ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + liftSum α β w) + 2 * (E₁ w + E₂ w) / f₀,
        t - (h₀ + liftSum α β w) - 2 * (E₁ w + E₂ w) / f₀} : Set ℝ),
      |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ w)
    (hfull : |maskCDF (sample ν n) S (movedCols x α β) (t - h₀) - gaussianMaxCDF A (t - h₀) -
      C (t - h₀)| ≤ Em)
    (hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
        (sample ν n).real {w | t - h₀ < movedCols x α β w j} ≤ Edel)
    (hC : |C (t - h₀) - C t| ≤ L * |h₀|)
    (crossing : (Em + Edel + K * h₀ ^ 2 + L * |h₀|) + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₁ w / f₀)} +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum α β w) - t| ≤
        2 * (2 * E₂ w / f₀)} ≤ v) :
    DoubleWild.InnerLevelData ν x b (b + (C t - h₀ * gt lam Bm t)) v :=
  DoubleWild.InnerLevelData.ofExpansion ν x b (b + (C t - h₀ * gt lam Bm t)) v t c f₀
    (Em + Edel + K * h₀ ^ 2 + L * |h₀|) (gaussianMaxCDF A) (fun w => h₀ + liftSum α β w) E₁ E₂ bad
    hf hGt hE slopeR slopeL retained deletion
    (moved_of_full ν x A Bm hl hcov α β S hK hD hR hGt C hfull hdel hC) crossing

end Section811
end OrdinaryWildThreeHalves
