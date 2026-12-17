/-
  §8.12, the inner retained comparison assembled: the retained fitted CDF equals the masked
  Gaussian reference plus the signed sum of the per-intersection first-order corrections, with the
  sieve, per-intersection and top-level errors explicit (`retained_first_order`); then against
  the full Gaussian max CDF (`mask_gap`) and moved into the threshold (`retained_vs_shifted`).
-/
import SelfNormalized.Section812Weight
import SelfNormalized.Section811SignedSieve

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- The signed sum of the first-order corrections over the retained intersections. -/
def corrSum {p : ℕ} (S : Finset (Fin p)) (CJ : Finset (Fin p) → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
    if J ⊆ S then CJ J else 0

/-- The summed decomposition errors. -/
def decErr {p : ℕ} (S : Finset (Fin p)) (r : Finset (Fin p) → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, if J ⊆ S then r J else 0

/-- **Retained fitted CDF to first order.** -/
theorem retained_first_order {n p : ℕ} (ν : ProbabilityMeasure ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (c t : ℝ) (x : Rows n p) (F e g CJ r : Finset (Fin p) → ℝ)
    (k : ℕ)
    (hF0 : ∀ J, ¬ J ⊆ keepColumns c x → F J = 0)
    (herr : ∀ J, J ⊆ keepColumns c x → J.card ≤ k + 1 →
      |maskMass (sample ν n) (keepColumns c x)
        (fun w : Vec n => fun j => column (resample x w) j) J t - F J| ≤ e J)
    (htop : ∀ J, J.card = k + 1 → J ⊆ keepColumns c x →
      |F J - maskMass (standardArray p) (keepColumns c x) (correlatedObservation A) J t| ≤ g J)
    (hdec : ∀ J, J ⊆ keepColumns c x → J.card ≤ k + 1 →
      |F J - maskMass (standardArray p) (keepColumns c x) (correlatedObservation A) J t - CJ J|
        ≤ r J)
    (he : ∀ J, 0 ≤ e J) (hg : ∀ J, 0 ≤ g J) :
    |retainedFitCDF ν c x t -
        maskCDF (standardArray p) (keepColumns c x) (correlatedObservation A) t -
        corrSum (keepColumns c x) CJ k| ≤
      2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) +
        2 * levelF (fun J => maskMass (standardArray p) (keepColumns c x)
          (correlatedObservation A) J t) (k + 1) +
        decErr (keepColumns c x) r k := by
  classical
  set S := keepColumns c x
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A) J t
  have base := retained_expansion_bound ν A c t x F e g k hF0 herr htop he hg
  have hM0 : ∀ J, ¬ J ⊆ S → M J = 0 := fun J hJ => by simp [M, maskMass, hJ]
  have hsum : |(∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J)) - corrSum S CJ k| ≤ decErr S r k := by
    unfold corrSum decErr
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hS : J ⊆ S
    · simp only [hS, if_true]; exact hdec J hS hc
    · simp only [hS, if_false, hF0 J hS, hM0 J hS, sub_zero, abs_zero, le_refl]
  have e : retainedFitCDF ν c x t - maskCDF (standardArray p) S (correlatedObservation A) t -
      corrSum S CJ k = (retainedFitCDF ν c x t - (maskCDF (standardArray p) S
        (correlatedObservation A) t + ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i *
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, (F J - M J))) +
      ((∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        (F J - M J)) - corrSum S CJ k) := by ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add base hsum)

/-- **Masked vs full Gaussian reference.** -/
theorem mask_gap {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) (s : ℝ) :
    |maskCDF (standardArray p) S (correlatedObservation A) s - gaussianMaxCDF A s| ≤
      ∑ j ∈ univ.filter (fun j => j ∉ S),
        (standardArray p).real {g | s < correlatedObservation A g j} := by
  classical
  set γ := standardArray p
  haveI : IsProbabilityMeasure γ := Measure.pi.instIsProbabilityMeasure _
  set Y := correlatedObservation A
  have ym : ∀ j, Measurable (fun g => Y g j) := fun j => by
    simp only [Y]; unfold correlatedObservation; fun_prop
  set E₁ := {g | ∀ j ∈ S, Y g j ≤ s}
  set E₂ := {g | ∀ j, Y g j ≤ s}
  have hsub : E₂ ⊆ E₁ := fun g hg j _ => hg j
  have hm₂ : MeasurableSet E₂ := by
    simp only [E₂, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (ym j) measurable_const
  have hdiff : E₁ \ E₂ ⊆ ⋃ j ∈ univ.filter (fun j => j ∉ S), {g | s < Y g j} := by
    intro g ⟨h1, h2⟩
    simp only [E₂, mem_setOf_eq, not_forall, not_le] at h2
    obtain ⟨j, hj⟩ := h2
    have hjS : j ∉ S := fun hjS => absurd (h1 j hjS) (not_le.mpr hj)
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hjS, hj⟩
  have hle : γ.real E₂ ≤ γ.real E₁ := measureReal_mono hsub
  unfold maskCDF gaussianMaxCDF
  change |γ.real E₁ - γ.real E₂| ≤ _
  rw [abs_of_nonneg (by linarith)]
  calc γ.real E₁ - γ.real E₂ = γ.real (E₁ \ E₂) := by
        rw [measureReal_diff hsub hm₂]
    _ ≤ γ.real (⋃ j ∈ univ.filter (fun j => j ∉ S), {g | s < Y g j}) :=
        measureReal_mono hdiff
    _ ≤ _ := measureReal_biUnion_finset_le _ _

/-- **Inner comparison against the shifted Gaussian target.** From the first-order retained
expansion at threshold `s` (error `Eret`), the mask gap and an `L`-Lipschitz correction `C`,
`retainedFitCDF(s) = gaussianMaxCDF A (s + C(t)/gt(t))` up to explicit errors. -/
theorem retained_vs_shifted {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c : ℝ) (y : Rows n p)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t Eret L : ℝ} (C : ℝ → ℝ)
    (hf : 0 < gt lam Bm t) (s : ℝ)
    (hret : |retainedFitCDF ν c y s -
      maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A) s - C s| ≤ Eret)
    (hC : |C s - C t| ≤ L * |s - t|) :
    |retainedFitCDF ν c y s - gaussianMaxCDF A (s + C t / gt lam Bm t)| ≤
      Eret + (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
        (standardArray p).real {g | s < correlatedObservation A g j}) + L * |s - t| +
      (3 * p / √lam) ^ 2 * (|s - t| + |C t| / gt lam Bm t) * (|C t| / gt lam Bm t) := by
  have hm := mask_gap A (keepColumns c y) s
  have ha : |retainedFitCDF ν c y s - gaussianMaxCDF A s - C s| ≤ Eret +
      ∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
        (standardArray p).real {g | s < correlatedObservation A g j} := by
    calc |retainedFitCDF ν c y s - gaussianMaxCDF A s - C s|
        = |(retainedFitCDF ν c y s - maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - C s) + (maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - gaussianMaxCDF A s)| := by ring_nf
      _ ≤ _ := (abs_add _ _).trans (add_le_add hret hm)
  exact retained_shift A Bm hl hcov C hf s _ ha hC

/-- Localized first-order Taylor: the derivative is only assumed `K`-Lipschitz at `t` on the
window `|x - t| ≤ R` containing the segment. -/
theorem shift_taylor_loc {G g : ℝ → ℝ} {t K R : ℝ} (hK : 0 ≤ K) (hG : ∀ x, HasDerivAt G (g x) x)
    (hg : ∀ x, |x - t| ≤ R → |g x - g t| ≤ K * |x - t|) (s h : ℝ) (hR : |s - t| + |h| ≤ R) :
    |G (s + h) - G s - h * g t| ≤ K * (|s - t| + |h|) * |h| := by
  set φ : ℝ → ℝ := fun x => G x - g t * x
  have hφ : ∀ x, HasDerivAt φ (g x - g t) x := fun x => by
    simpa using (hG x).sub ((hasDerivAt_id x).const_mul (g t))
  have hb : ∀ x ∈ uIcc s (s + h), ‖g x - g t‖ ≤ K * (|s - t| + |h|) := fun x hx => by
    rw [Real.norm_eq_abs]
    have : |x - s| ≤ |h| := by
      have := Set.abs_sub_left_of_mem_uIcc hx
      simpa using this
    have hxt : |x - t| ≤ |s - t| + |h| := by
      calc |x - t| = |(x - s) + (s - t)| := by ring_nf
        _ ≤ |x - s| + |s - t| := abs_add _ _
        _ ≤ _ := by linarith
    exact (hg x (hxt.trans hR)).trans (mul_le_mul_of_nonneg_left hxt hK)
  have := (convex_uIcc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (fun x _ => (hφ x).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simp only [φ, Real.norm_eq_abs] at this
  calc |G (s + h) - G s - h * g t| = |G (s + h) - g t * (s + h) - (G s - g t * s)| := by ring_nf
    _ ≤ K * (|s - t| + |h|) * |s + h - s| := this
    _ = _ := by ring_nf

/-- **Named input from [18, Lemma D.4] (part of `W1`)**: the density of the Gaussian maximum is
`K`-Lipschitz at the central threshold `t` on a window of radius `R` (the paper's bounded
`|G''|/f²` with `f ≍ λ`). -/
def DensityLip (lam : ℝ) {p : ℕ} (Bm : Matrix (Fin p) (Fin p) ℝ) (t K R : ℝ) : Prop :=
  ∀ x, |x - t| ≤ R → |gt lam Bm x - gt lam Bm t| ≤ K * |x - t|

/-- **Inner comparison, dimension-free form.** As `retained_vs_shifted`, with the curvature of the
Gaussian maximum taken from `DensityLip` instead of the crude `(3p/√λ)²`. -/
theorem retained_vs_shifted_loc {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c : ℝ) (y : Rows n p)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {t Eret L K R : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm t K R) (C : ℝ → ℝ) (hf : 0 < gt lam Bm t) (s : ℝ)
    (hR : |s - t| + |C t| / gt lam Bm t ≤ R)
    (hret : |retainedFitCDF ν c y s -
      maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A) s - C s| ≤ Eret)
    (hC : |C s - C t| ≤ L * |s - t|) :
    |retainedFitCDF ν c y s - gaussianMaxCDF A (s + C t / gt lam Bm t)| ≤
      Eret + (∑ j ∈ univ.filter (fun j => j ∉ keepColumns c y),
        (standardArray p).real {g | s < correlatedObservation A g j}) + L * |s - t| +
      K * (|s - t| + |C t| / gt lam Bm t) * (|C t| / gt lam Bm t) := by
  have hm := mask_gap A (keepColumns c y) s
  have hh : |C t / gt lam Bm t| = |C t| / gt lam Bm t := by rw [abs_div, abs_of_pos hf]
  have ht := shift_taylor_loc hK (Gt_hasDeriv hl Bm) hD s (C t / gt lam Bm t) (by rw [hh]; exact hR)
  rw [hh] at ht
  rw [gaussMax_eq_Gt A Bm hl hcov]
  rw [gaussMax_eq_Gt A Bm hl hcov] at hm
  have e : C t / gt lam Bm t * gt lam Bm t = C t := by field_simp
  rw [e] at ht
  calc |retainedFitCDF ν c y s - Gt lam Bm (s + C t / gt lam Bm t)|
      = |(retainedFitCDF ν c y s - maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - C s) + (maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - Gt lam Bm s) + (C s - C t) -
          (Gt lam Bm (s + C t / gt lam Bm t) - Gt lam Bm s - C t)| := by ring_nf
    _ ≤ |retainedFitCDF ν c y s - maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - C s| + |maskCDF (standardArray p) (keepColumns c y)
            (correlatedObservation A) s - Gt lam Bm s| + |C s - C t| +
          |Gt lam Bm (s + C t / gt lam Bm t) - Gt lam Bm s - C t| := by
        refine (abs_sub _ _).trans (add_le_add_right ?_ _)
        exact (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := by gcongr

/-- The signed correction sum inherits Lipschitz bounds from its terms. -/
theorem corrSum_lip {p : ℕ} (S : Finset (Fin p)) (C₁ C₂ LJ : Finset (Fin p) → ℝ) (k : ℕ)
    (δ : ℝ) (h : ∀ J, J ⊆ S → |C₁ J - C₂ J| ≤ LJ J * δ) :
    |corrSum S C₁ k - corrSum S C₂ k| ≤ decErr S LJ k * δ := by
  classical
  unfold corrSum decErr
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  by_cases hS : J ⊆ S
  · simp only [hS, if_true]; exact h J hS
  · simp [hS]

end Section811
end OrdinaryWildThreeHalves
