/-
  A retained column can be evaluated on a bounded surrogate parent whenever
  the entire column agrees with the original parent. This persists under
  *both* draws of weights and after the second centering. In particular the
  rule deciding which columns to retain is recomputed from the data.
-/
import SelfNormalized.Section812Glue

open Real MeasureTheory Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open RetainedSieve

variable {n p : ℕ} {x y : Rows n p} {T : Finset (Fin p)}

/-- The columns in T agree entry by entry. -/
def AgreeCols (x y : Rows n p) (T : Finset (Fin p)) : Prop :=
  ∀ j ∈ T, ∀ i, x i j = y i j

namespace AgreeCols

theorem weighted (h : AgreeCols x y T) (w : Vec n) :
    AgreeCols (resample x w) (resample y w) T := by
  intro j hj i
  simp only [resample, h j hj]

theorem column_eq (h : AgreeCols x y T) {j : Fin p} (hj : j ∈ T) :
    column x j = column y j := by
  simp only [column, h j hj]

theorem keep_eq (h : AgreeCols x y T) (c : ℝ) :
    keepColumns c x ∩ T = keepColumns c y ∩ T := by
  ext j
  by_cases hj : j ∈ T
  · have he : (fun i => x i j) = fun i => y i j := funext (h j hj)
    simp only [mem_inter, mem_keep, omittedColumn, Set.mem_setOf_eq, he]
  · simp [hj]

theorem masked_resample (h : AgreeCols x y T) (ν : ProbabilityMeasure ℝ)
    (g : Vec n → ℝ) (s : ℝ) {S : Finset (Fin p)} (hS : S ⊆ T) :
    maskCDF (sample ν n) S (fun w j => column (resample x w) j + g w) s =
      maskCDF (sample ν n) S (fun w j => column (resample y w) j + g w) s := by
  unfold maskCDF
  congr 1
  ext w
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hw j hj
    rw [← (h.weighted w).column_eq (hS hj)]
    exact hw j hj
  · intro hw j hj
    rw [(h.weighted w).column_eq (hS hj)]
    exact hw j hj

/-- Equality after both draws, with the data-dependent bootstrap sieve. -/
theorem double_mask (h : AgreeCols x y T) (ν : ProbabilityMeasure ℝ)
    (c s : ℝ) (w : Vec n) :
    maskCDF (sample ν n) (keepColumns c (resample x w) ∩ T)
      (fun z => column (resample (resample x w) z)) s =
    maskCDF (sample ν n) (keepColumns c (resample y w) ∩ T)
      (fun z => column (resample (resample y w) z)) s := by
  rw [(h.weighted w).keep_eq c]
  simpa only [add_zero] using
    (h.weighted w).masked_resample ν (fun _ => 0) s
      (S := keepColumns c (resample y w) ∩ T) inter_subset_right

/-- The two crossing sums transfer exactly on any subset of the agreement set. -/
theorem cross_sum (h : AgreeCols x y T) (ν : ProbabilityMeasure ℝ)
    (g V : Vec n → ℝ) (s ω : ℝ) {S : Finset (Fin p)} (hS : S ⊆ T) :
    ∑ j ∈ S, (sample ν n).real {w | |column (resample x w) j + g w - s| ≤ V w ∧
      V w ≤ ω ∧ |g w| ≤ ω} =
    ∑ j ∈ S, (sample ν n).real {w | |column (resample y w) j + g w - s| ≤ V w ∧
      V w ≤ ω ∧ |g w| ≤ ω} := by
  refine sum_congr rfl fun j hj => ?_
  congr 1
  ext w
  simp only [Set.mem_setOf_eq]
  rw [(h.weighted w).column_eq (hS hj)]

end AgreeCols

/-- A uniform bound on the additional deleted mass can be included in the
retained width before inversion. The factor two also absorbs the change of
the two evaluation levels. -/
theorem retained_reprice {err extra base a r d f E : ℝ}
    (hf : 0 < f) (ha : 0 ≤ a) (hslope : 4 * a ≤ f) (he : 0 ≤ E)
    (h : err ≤ base + a * d) (hd : d ≤ r + 2 * E / f)
    (hE : E = 2 * (base + a * r) + 2 * extra) :
    err + extra ≤ E := by
  have h₁ := mul_le_mul_of_nonneg_left hd ha
  have h₂ : a * (2 * E / f) ≤ E / 2 := by
    rw [show a * (2 * E / f) = 2 * a * E / f by ring, div_le_iff₀ hf]
    nlinarith [mul_le_mul_of_nonneg_right hslope he]
  rw [mul_add] at h₁
  linarith

end Section811
end OrdinaryWildThreeHalves
