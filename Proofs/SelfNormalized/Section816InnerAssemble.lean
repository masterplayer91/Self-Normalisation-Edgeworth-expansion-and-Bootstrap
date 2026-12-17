/-
  Inner ingredients for the original (unbounded) data. The columns used
  in the retained expansion and their crossing probabilities can be evaluated
  on the bounded surrogate. Only the marked-column deletion probabilities
  and the final score and quantile are evaluated on unbounded columns.

  The price contains one weight failure cost per crossing and one cost
  for inversion. No condition on a width outside the good event is needed.
-/
import SelfNormalized.Section816InnerWidth
import SelfNormalized.Section816InnerPrice

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m d k : ℕ} [NeZero n] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec (m + 1))} {B C h M κ K M₆ : ℝ}
  (R : InnerCuts ν B C h) {x : Rows n (m + 1)}
  {t lam κE κH Rs c₀ : ℝ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {bad : Set (Vec n)}

def InnerCuts.innerPrice
    (F : RetainedFactoryG ν d (R.parent x) t k A B₀ κX κY lam (kfSel c₀ R.cutoff x)
      κE κH bad Rs c₀)
    (Em Edel C₂ Lip L f ε CXD : ℝ) (FIL FXD Fdel : RQ n)
    (I : Fin (m + 1) → Finset (Fin n)) : ℝ :=
  let z := h0F ν (R.parent x) A B₀ lam t κX κY κE κH
  let β := betaF (R.parent x) B₀ lam t
  (Em + Edel + C₂ * (1 + Real.log (m + 1 : ℕ)) * z ^ 2 + Lip * |z|) +
    (sample ν n).real bad +
    R.crossPrice x (t - z) L β I (F.originRQ f ε CXD FIL FXD Fdel) bad +
    R.crossPrice x (t - z) L β I (Fdel.smul (8 / f)) bad

set_option maxHeartbeats 2200000 in
/-- Positive-level assembly, including the exact identities used for
the common Gaussian matrix, quantile and signed shift. -/
theorem InnerCuts.assemble (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    (F : RetainedFactoryG ν d (R.parent x) t k A B₀ κX κY lam (kfSel c₀ R.cutoff x)
      κE κH bad Rs c₀)
    {η c C₂ r₀ b f : ℝ} (reg : GaussMaxRegular κ K η c C₂ r₀)
    (pop : PopFactor κ K A B₀ lam) (unit : ∀ j, ∑ l, A j l ^ 2 = 1)
    (hGt : gaussianMaxCDF A t = b) (hb : b ∈ Set.Icc (η / 2) (1 - η / 2))
    (hC₂ : 0 ≤ C₂) (hf : 0 < f) (hc : f ≤ c)
    (hL₀ : 0 ≤ F.L₀) (hR : 0 ≤ F.R₀) (hX : 0 < F.Xs) (hP : 0 ≤ F.Pe)
    (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f) (hr : Rs ≤ r₀)
    (hrange : ∀ w ∉ bad, |RetainedFactoryG.originShift ν (R.parent x) A B₀ κX κY lam t κE κH w| +
      2 * (F.originWidth f w + delW ν x c₀ (t - Rs) w) / f ≤ Rs)
    {L ε CXD : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hCXD : 0 ≤ CXD)
    (hp : 0 < t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH)
    (hu : t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH ≤ C * Real.sqrt (logSize n (m + 1)))
    {FIL FXD Fdel : RQ n} (gIL : FIL.Good ν) (gXD : FXD.Good ν) (gdel : Fdel.Good ν)
    (hshape : ∀ w, F.icw w = Real.sqrt
      (RetainedFactoryG.originShift ν (R.parent x) A B₀ κX κY lam t κE κH w ^ 2 + 3 * F.R₀ * F.IL w))
    (hIL : ∀ w ∉ bad, F.IL w ≤ FIL.eval w)
    (hXD : ∀ w ∉ bad, F.XD w + XDfun ν R.cutoff x (t - Rs) w ≤ CXD + FXD.eval w)
    (hdel : ∀ w ∉ bad, delW ν x c₀ (t - Rs) w ≤ Fdel.eval w)
    {Em Edel Lip : ℝ} (H : ℝ → ℝ)
    (hfull : |maskCDF (sample ν n) (unmarkedSel R.cutoff x)
      (movedCols (R.parent x) 0 (betaF (R.parent x) B₀ lam t))
      (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) -
      gaussianMaxCDF A (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) -
      H (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH)| ≤ Em)
    (hmark : ∑ j ∈ univ.filter (fun j => j ∉ unmarkedSel R.cutoff x),
      (sample ν n).real {w | t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH <
        movedCols x 0 (betaF (R.parent x) B₀ lam t) w j} ≤ Edel)
    (hLip : |H (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) - H t| ≤
      Lip * |h0F ν (R.parent x) A B₀ lam t κX κY κE κH|) :
    ∃ I : Fin (m + 1) → Finset (Fin n), ∀ v : ℝ,
      R.innerPrice F Em Edel C₂ Lip L f ε CXD FIL FXD Fdel I ≤ v →
      ∃ J : InnerIngredients ν x b v, J.A = A ∧ J.t = t ∧ J.shift =
        H t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH * gt lam B₀ t := by
  let z := h0F ν (R.parent x) A B₀ lam t κX κY κE κH
  let β := betaF (R.parent x) B₀ lam t
  let E₁ := F.originWidth f
  let E₂ := delW ν x c₀ (t - Rs)
  have hE : ∀ w, 0 < E₁ w + E₂ w :=
    fun w => add_pos_of_pos_of_nonneg (F.originWidth_pos hf hL₀ hR hX hP w)
      (delW_nonneg ν x c₀ (t - Rs) w)
  have ha := add_nonneg hL₀ (mul_nonneg F.hK₀ F.hic₀)
  have hlev : ∀ w ∉ bad, ∀ s ∈ ({t - (z + liftSum 0 β w) + 2 * (E₁ w + E₂ w) / f,
      t - (z + liftSum 0 β w) - 2 * (E₁ w + E₂ w) / f} : Set ℝ),
      |retainedFitCDF ν c₀ (resample x w) s - gaussianMaxCDF A (s + (z + liftSum 0 β w))| ≤ E₁ w ∧
      |retainedFitCDF ν c₀ (resample x w) s - fitCDF ν (resample x w) s| ≤ E₂ w := by
    intro w hw
    refine (R.agree x).retained_levels ν w (c₀ := c₀) (Rs := Rs)
      (base := F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 +
        (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w)
      hf ha hslope (F.originWidth_pos hf hL₀ hR hX hP w).le rfl rfl (hrange w hw) ?_
    intro s hst
    obtain ⟨H', hH'⟩ := F.err_le w hw s hst
    exact H'.bound.trans ((le_add_of_nonneg_right
      (extraDel_nonneg ν c₀ _ (R.boot x w) s)).trans hH')
  have hsl := fun w hw =>
    slopes_of_reg reg pop unit (t := t) (by rw [hGt]; exact hb.1) (by rw [hGt]; exact hb.2) hc
      (δ := 2 * (E₁ w + E₂ w) / f) (div_nonneg (mul_nonneg (by norm_num) (hE w).le) hf.le)
      ((le_add_of_nonneg_left (abs_nonneg _)).trans ((hrange w hw).trans hr))
  obtain ⟨I, hI⟩ := R.crossPrice_bound data hs hx hp hu hL
  have hx₁ := hI β _ (F.originRQ_good hf hε hCXD gIL gXD gdel hL₀ hR hX hP)
    bad (fun w => 2 * (2 * E₁ w / f)) (F.originRQ_bound hf hε hL₀ hR hshape hIL hXD hdel)
  have hx₂ := hI β (Fdel.smul (8 / f)) (gdel.smul (by positivity))
    bad (fun w => 2 * (2 * E₂ w / f))
    (fun w hw => RetainedFactoryG.deletionRQ_bound hf w (hdel w hw))
  have heq : ∀ w, score (resample x w) + (z + liftSum 0 β w) - t =
      score (resample x w) + liftSum 0 β w - (t - z) := fun _ => by ring
  refine ⟨I, fun v hv => ?_⟩
  let J : InnerIngredients ν x b v := {
    A := A, Bm := B₀, lam := lam, hl := pop.1, hcov := pop.2.1
    t := t, c := c₀, f₀ := f, h₀ := z
    K := C₂ * (1 + Real.log (m + 1 : ℕ)), R := |z|, L := Lip
    Em := Em, Edel := Edel, α := 0, β := β, S := unmarkedSel R.cutoff x
    E₁ := E₁, E₂ := E₂, bad := bad, C := H
    hK := by
      have : 0 ≤ Real.log (m + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
      positivity
    hD := densityLip_of_reg reg pop unit (t := t) (by rw [hGt]; exact hb.1)
      (by rw [hGt]; exact hb.2) _
    hR := le_rfl, hf := hf, hGt := hGt, hE := fun w _ => hE w
    slopeR := fun w hw => (hsl w hw).1
    slopeL := fun w hw => (hsl w hw).2
    retained := fun w hw s hst => (hlev w hw s hst).1
    deletion := fun w hw s hst => (hlev w hw s hst).2
    hfull := by
      unfold movedCols
      rw [(R.agree x).masked_resample ν (liftSum 0 β) (t - z) (S := unmarkedSel R.cutoff x)
        (fun _ hx => hx)]
      exact hfull
    hdel := hmark
    hC := hLip
    crossing := by
      simp only [heq]
      exact (add_le_add (add_le_add le_rfl hx₁) hx₂).trans hv }
  exact ⟨J, rfl, rfl, rfl⟩

end Section811
end OrdinaryWildThreeHalves
