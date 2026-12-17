/-
  W5 for the unclamped fitted quantile from a retained factory on a
  bounded parent. The original data-dependent marking rule is preserved.
-/
import SelfNormalized.Section816InnerReprice
import SelfNormalized.Section814E2G
import SelfNormalized.Section814GaussReg

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

namespace RetainedFactoryG

variable {n m d k : ℕ} {ν : ProbabilityMeasure ℝ} {x y : Rows n (m + 1)}
  {t lam κE κH Rs c₀ c₁ : ℝ}
  {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {bad : Set (Vec n)}
  (F : RetainedFactoryG ν d y t k A B₀ κX κY lam (kfSel c₀ c₁ x) κE κH bad Rs c₀)

def originShift (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1))
    (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam t κE κH : ℝ) (w : Vec n) : ℝ :=
  linH0d ν y (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
    (gt lam B₀ t) + liftSum 0 (linBeta y (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w

def originWidth (f : ℝ) (w : Vec n) : ℝ :=
  F.E₁ (linH0d ν y (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
    κX κY κE κH (gt lam B₀ t)) f
    (liftSum 0 (linBeta y (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)))
    (delW ν x c₀ (t - Rs)) w + 2 * XDfun ν c₁ x (t - Rs) w

theorem originWidth_pos {f : ℝ} (hf : 0 < f) (hL : 0 ≤ F.L₀) (hR : 0 ≤ F.R₀)
    (hX : 0 < F.Xs) (hP : 0 ≤ F.Pe) (w : Vec n) : 0 < F.originWidth f w := by
  have := F.hIL w
  have := F.hXD w
  have := F.hK₀
  have := F.hic₀
  have := delW_nonneg ν x c₀ (t - Rs) w
  have := XDfun_nonneg ν c₁ x (t - Rs) w
  unfold originWidth E₁
  positivity

theorem originWidth_integrable (f : ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |originShift ν y A B₀ κX κY lam t κE κH w|) (sample ν n))
    (hXD : Integrable F.XD (sample ν n)) (hic : Integrable (fun w => F.icw w ^ 2) (sample ν n)) :
    Integrable (F.originWidth f) (sample ν n) := by
  unfold originWidth
  refine Integrable.add ?_ ((XDfun_integrable ν c₁ x (t - Rs)).const_mul 2)
  exact F.E₁_integrable _ _ hIL hlin (delW_integrable ν x c₀ _) hXD hic

/-- The Gaussian slope hypotheses come from the regularity bound at the
central level. The two widths use the original, unclamped x. -/
theorem fit_rank_on_original
    (hy : AgreeCols x y (unmarkedSel c₁ x)) {κ K η c C₂ r₀ b f : ℝ}
    (reg : GaussMaxRegular κ K η c C₂ r₀) (pop : PopFactor κ K A B₀ lam)
    (unit : ∀ j, ∑ l, A j l ^ 2 = 1) (hGt : gaussianMaxCDF A t = b)
    (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)) (hf : 0 < f) (hc : f ≤ c)
    (hL : 0 ≤ F.L₀) (hR : 0 ≤ F.R₀) (hX : 0 < F.Xs) (hP : 0 ≤ F.Pe)
    (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f) (hr : Rs ≤ r₀)
    (w : Vec n) (hw : w ∉ bad)
    (hrange : |originShift ν y A B₀ κX κY lam t κE κH w| +
      2 * (F.originWidth f w + delW ν x c₀ (t - Rs) w) / f ≤ Rs) :
    |quantile (fitCDF ν (resample x w)) b - (t - originShift ν y A B₀ κX κY lam t κE κH w)| ≤
      2 * (F.originWidth f w + delW ν x c₀ (t - Rs) w) / f := by
  have he := F.originWidth_pos hf hL hR hX hP w
  have hd := delW_nonneg ν x c₀ (t - Rs) w
  have hf' : 0 ≤ 2 * (F.originWidth f w + delW ν x c₀ (t - Rs) w) / f := by positivity
  have hδ := (le_add_of_nonneg_left (abs_nonneg _)).trans (hrange.trans hr)
  obtain ⟨h₁, h₂⟩ := slopes_of_reg reg pop unit (t := t) (by rw [hGt]; exact hb.1)
    (by rw [hGt]; exact hb.2) hc hf' hδ
  have ha := add_nonneg hL (mul_nonneg F.hK₀ F.hic₀)
  refine hy.fit_rank ν w (c₀ := c₀) (Rs := Rs)
    (base := F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 +
      (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w)
    hf ha hslope he rfl rfl hrange hGt h₁ h₂ ?_
  intro s hs
  obtain ⟨H, hH⟩ := F.err_le w hw s hs
  exact H.bound.trans ((le_add_of_nonneg_right
    (extraDel_nonneg ν c₀ (kfSel c₀ c₁ x) (resample y w) s)).trans hH)

end RetainedFactoryG
end Section811
end OrdinaryWildThreeHalves
