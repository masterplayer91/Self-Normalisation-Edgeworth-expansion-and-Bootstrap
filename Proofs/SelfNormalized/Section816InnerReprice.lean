/-
  Inverting the retained CDF computed on an agreeing parent. Both
  omission prices refer to draws from the original parent, including
  the columns marked only after the first bootstrap.
-/
import SelfNormalized.Section816InnerTransfer
import SelfNormalized.Section814DoubleDel
import SelfNormalized.Section814E2

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve

variable {n p : ℕ} {x y : Rows n p} {c₀ c₁ t Rs : ℝ}

theorem AgreeCols.retained_kf (h : AgreeCols x y (unmarkedSel c₁ x))
    (ν : ProbabilityMeasure ℝ) (c₀ s : ℝ) (w : Vec n) :
    retainedG ν (kfSel c₀ c₁ x) (resample x w) s =
      retainedG ν (kfSel c₀ c₁ x) (resample y w) s :=
  h.double_mask ν c₀ s w

theorem AgreeCols.retained_fit (h : AgreeCols x y (unmarkedSel c₁ x))
    (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) {s₀ s : ℝ} (hs : s₀ ≤ s) (w : Vec n) :
    |retainedFitCDF ν c₀ (resample x w) s - retainedG ν (kfSel c₀ c₁ x) (resample y w) s| ≤
      XDfun ν c₁ x s₀ w := by
  rw [← h.retained_kf ν c₀ s w]
  refine (retainedFit_vs_G ν c₀ (kfSel c₀ c₁ x) (resample x w) s
    (kfSel_sub _ _ _ _)).trans ?_
  exact (Finset.sum_le_sum fun _ _ => measureReal_mono (fun _ hw => hs.trans_lt hw)).trans
    (extraDel_le_XD ν c₀ c₁ x s₀ w)

/-- A linear-in-level estimate for the surrogate gives the two CDF
inequalities needed by the quantile argument at the original parent. -/
theorem AgreeCols.retained_levels [NeZero p] (hy : AgreeCols x y (unmarkedSel c₁ x))
    (ν : ProbabilityMeasure ℝ) (w : Vec n) {G : ℝ → ℝ} {h f a base E₁ E₂ : ℝ}
    (hf : 0 < f) (ha : 0 ≤ a) (hslope : 4 * a ≤ f) (he : 0 ≤ E₁)
    (he₂ : E₂ = delW ν x c₀ (t - Rs) w)
    (he₁ : E₁ = 2 * (base + a * (|h| + 2 * E₂ / f)) + 2 * XDfun ν c₁ x (t - Rs) w)
    (hrange : |h| + 2 * (E₁ + E₂) / f ≤ Rs)
    (hret : ∀ s, |s - t| ≤ Rs →
      |retainedG ν (kfSel c₀ c₁ x) (resample y w) s - G (s + h)| ≤ base + a * |s - t|)
    (s : ℝ) (hs : s ∈ ({t - h + 2 * (E₁ + E₂) / f, t - h - 2 * (E₁ + E₂) / f} : Set ℝ)) :
    |retainedFitCDF ν c₀ (resample x w) s - G (s + h)| ≤ E₁ ∧
    |retainedFitCDF ν c₀ (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ := by
  have hd : 0 ≤ E₂ := he₂.symm ▸ delW_nonneg ν x c₀ (t - Rs) w
  have hdist := RetainedFactoryG.level_dist (add_nonneg he hd) hf hs
  have hsr := hdist.trans hrange
  have hl : t - Rs ≤ s := by linarith [(abs_le.mp hsr).1]
  refine ⟨?_, (deletion_delW ν x c₀ (t - Rs) w hl).trans_eq he₂.symm⟩
  have hd' : |s - t| ≤ |h| + 2 * E₂ / f + 2 * E₁ / f := by
    convert hdist using 1
    ring
  have hprice := retained_reprice hf ha hslope he (hret s hsr) hd' he₁
  refine (abs_sub_le _ (retainedG ν (kfSel c₀ c₁ x) (resample y w) s) _).trans ?_
  linarith [hy.retained_fit ν c₀ hl w]

/-- W5 at the original sample, with a center computed on the surrogate. -/
theorem AgreeCols.fit_rank [NeZero p] (hy : AgreeCols x y (unmarkedSel c₁ x))
    (ν : ProbabilityMeasure ℝ) (w : Vec n) {G : ℝ → ℝ} {b h f a base E₁ E₂ : ℝ}
    (hf : 0 < f) (ha : 0 ≤ a) (hslope : 4 * a ≤ f) (he : 0 < E₁)
    (he₂ : E₂ = delW ν x c₀ (t - Rs) w)
    (he₁ : E₁ = 2 * (base + a * (|h| + 2 * E₂ / f)) + 2 * XDfun ν c₁ x (t - Rs) w)
    (hrange : |h| + 2 * (E₁ + E₂) / f ≤ Rs)
    (hGt : G t = b)
    (slopeR : G t + f * (2 * (E₁ + E₂) / f) ≤ G (t + 2 * (E₁ + E₂) / f))
    (slopeL : G (t - 2 * (E₁ + E₂) / f) ≤ G t - f * (2 * (E₁ + E₂) / f))
    (hret : ∀ s, |s - t| ≤ Rs →
      |retainedG ν (kfSel c₀ c₁ x) (resample y w) s - G (s + h)| ≤ base + a * |s - t|) :
    |quantile (fitCDF ν (resample x w)) b - (t - h)| ≤ 2 * (E₁ + E₂) / f := by
  have hd : 0 ≤ E₂ := he₂.symm ▸ delW_nonneg ν x c₀ (t - Rs) w
  have hlev := hy.retained_levels ν w hf ha hslope he.le he₂ he₁ hrange hret
  exact DoubleWild.fit_rank_of_retained ν (resample x w) c₀ (add_pos_of_pos_of_nonneg he hd)
    hf hGt slopeR slopeL (fun s hs => (hlev s hs).1) (fun s hs => (hlev s hs).2)

end Section811
end OrdinaryWildThreeHalves
