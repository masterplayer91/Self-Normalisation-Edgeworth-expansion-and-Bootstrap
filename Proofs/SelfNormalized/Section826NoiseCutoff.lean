import SelfNormalized.Section826GramSlots2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open scoped ContDiff

/-- Compactly supported smooth cutoff on the scatter coordinates. A product
of scalar bumps works directly with the sup norm, also in dimension zero. -/
theorem exists_scatter_cutoff (p : ℕ) {d : ℝ} (dp : 0 < d) :
    ∃ χ : (degreeSlots p 2 → ℝ) → ℝ,
      (∀ t, χ t ∈ Icc (0:ℝ) 1) ∧
      (∀ t, ‖t‖ ≤ d → χ t = 1) ∧ (∀ t, 2*d ≤ ‖t‖ → χ t = 0) ∧
      HasCompactSupport χ ∧
      ∀ m : ℕ, ContDiff ℝ m χ ∧ ∃ D : ℝ, 1 ≤ D ∧
        ∀ t, ∀ j ≤ m, ‖iteratedFDeriv ℝ j χ t‖ ≤ D := by
  let ι := ↥(degreeSlots p 2)
  let f : ContDiffBump (0 : ℝ) := ⟨d,2*d,dp,by linarith⟩
  let χ := fun t : ι → ℝ => ∏ j, f (t j)
  have far (t : ι → ℝ) (h : 2*d ≤ ‖t‖) : χ t = 0 := by
    have hh : ¬ ∀ j, ‖t j‖ < 2*d := fun e =>
      not_lt.mpr h ((pi_norm_lt_iff (by positivity : 0 < 2*d)).mpr e)
    push_neg at hh
    obtain ⟨j,hj⟩ := hh
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply f.zero_of_le_dist
    rw [dist_zero_right]
    exact hj
  have cc : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ι → ℝ) (2*d))
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h => ht (far t h)
  refine ⟨χ,?_,?_,far,cc,?_⟩
  · intro t
    exact ⟨Finset.prod_nonneg (fun _ _ => f.nonneg),
      Finset.prod_le_one (fun _ _ => f.nonneg) (fun _ _ => f.le_one)⟩
  · intro t ht
    apply Finset.prod_eq_one
    intro j _
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_pi_norm t j).trans ht
  intro m
  have sm (k : ℕ) : ContDiff ℝ k χ := by
    apply contDiff_prod
    intro i _
    exact f.contDiff.comp (contDiff_apply ℝ ℝ i)
  have bd (j : ℕ) : ∃ H : ℝ, ∀ t, ‖iteratedFDeriv ℝ j χ t‖ ≤ H := by
    exact ((sm j).continuous_iteratedFDeriv (m:=j) le_rfl).bounded_above_of_compact_support
      (cc.iteratedFDeriv j)
  choose H hh using bd
  let L := ∑ j ∈ Finset.range (m+1), max (H j) 0
  have ln : 0 ≤ L := Finset.sum_nonneg (fun _ _ => le_max_right ..)
  refine ⟨sm m,1+L,le_add_of_nonneg_right ln,?_⟩
  intro t j hj
  exact (hh j t).trans ((le_max_left _ _).trans ((Finset.single_le_sum
    (f:=fun i => max (H i) 0) (fun _ _ => le_max_right ..)
    (Finset.mem_range.mpr (by omega : j < m+1))).trans (le_add_of_nonneg_left zero_le_one)))

#print axioms exists_scatter_cutoff
end SelfNormalized.TwoRunBounds
end
