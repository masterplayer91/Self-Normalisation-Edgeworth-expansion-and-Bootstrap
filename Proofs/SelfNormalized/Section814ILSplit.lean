/-
  GAP 6, part 1: the inner linearization width `IL` without full-dimension sample Gaussian
  functionals. By the Bonferroni sieve identities `corrSum_edge` / `corrSum_high`, the terms
  `|edgeFull − κE|` and `|highFull − κH|` (Gaussian functionals of the full resample lift law)
  are replaced by the blockwise sieve sums `|corrSum S edgeCJ − κE|`, `|corrSum S highCJ − κH|`
  plus the level-`(k+2)` tails, which are bounded on the population sieve (`edgeTail_pop`,
  `highTail_pop`).
-/
import SelfNormalized.Section814E1G

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- The blockwise inner linearization width. -/
def ILsplit (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1))
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (w : Vec n) : ℝ :=
  (covLin ν x t H κX κY w + 2 * edgeTail ν (resample x w) t (c (resample x w)) k +
      |corrSum (c (resample x w)) (edgeCJ ν (resample x w) t) k - κE|) / g +
    (2 * highTail ν d (resample x w) t (c (resample x w)) k +
      |corrSum (c (resample x w)) (highCJ ν d (resample x w) t) k - κH|) / g

/-- **The `IL` bound of `RetainedFactoryG.data` from the blockwise width.** -/
theorem IL_le_split (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1))
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (hg : 0 < g) (w : Vec n) :
    innerLinWG ν x c t k H κX κY κE g w +
        (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
          highTail ν d (resample x w) t (c (resample x w)) k) / g ≤
      ILsplit ν d x c t k H κX κY κE κH g w := by
  set y := resample x w
  set S := c y
  have he := corrSum_edge ν y t S k
  have hh := corrSum_high ν d y t S k
  have e1 : |edgeFull ν y t S - κE| ≤ edgeTail ν y t S k + |corrSum S (edgeCJ ν y t) k - κE| := by
    calc |edgeFull ν y t S - κE|
        = |(edgeFull ν y t S - corrSum S (edgeCJ ν y t) k) + (corrSum S (edgeCJ ν y t) k - κE)| := by
          ring_nf
      _ ≤ |edgeFull ν y t S - corrSum S (edgeCJ ν y t) k| + |corrSum S (edgeCJ ν y t) k - κE| :=
          abs_add _ _
      _ ≤ _ := by rw [abs_sub_comm]; linarith
  have e2 : |highFull ν d y t S - κH| ≤
      highTail ν d y t S k + |corrSum S (highCJ ν d y t) k - κH| := by
    calc |highFull ν d y t S - κH|
        = |(highFull ν d y t S - corrSum S (highCJ ν d y t) k) +
            (corrSum S (highCJ ν d y t) k - κH)| := by ring_nf
      _ ≤ |highFull ν d y t S - corrSum S (highCJ ν d y t) k| +
            |corrSum S (highCJ ν d y t) k - κH| := abs_add _ _
      _ ≤ _ := by rw [abs_sub_comm]; linarith
  unfold innerLinWG ILsplit
  rw [div_add_div_same, div_add_div_same]
  refine div_le_div_of_nonneg_right ?_ hg.le
  linarith

end Section811
end OrdinaryWildThreeHalves
