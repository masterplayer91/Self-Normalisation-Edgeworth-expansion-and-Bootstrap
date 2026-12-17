/-
  Combined positive-window constructor for the inner ingredients. No
  retained factory or deletion width is assumed. The remaining inputs are
  the analytic bounds on the comparison and its linearization, the moved
  comparison, and numerical smallness and price inequalities.
-/
import SelfNormalized.Section816InnerDeletion

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
namespace InnerCuts
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ} [NeZero n] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec (m + 1))} {B C h M κ K M₆ : ℝ}
  (R : InnerCuts ν B C h) {x : Rows n (m + 1)}

set_option maxHeartbeats 4000000 in
/-- Produce the ingredients consumed by gatedInputsOf, with the matrix,
center and signed shift explicitly identified. -/
theorem positive_ingredients (data : dataClass6 P M κ K M₆) (kp : 0 < κ) (Kp : 0 < K)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {t Rs lam κE κH c₀ : ℝ} (hr : 0 ≤ Rs) (ht : 0 < t - Rs)
    (hu : t + Rs ≤ C * Real.sqrt (logSize n (m + 1)))
    {d k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (pop : PopFactor κ K A B₀ lam)
    {η c C₂ r₀ : ℝ} (reg : GaussMaxRegular κ K η c C₂ r₀)
    (hc : 0 < c) (hC₂ : 0 ≤ C₂) (hr₀ : 0 < r₀)
    (hcentral : gaussianMaxCDF A t ∈ Set.Icc (η / 2) (1 - η / 2))
    {c₀' Cb : ℝ} (hD1 : BlockD4First κ K Cb) (hD2 : BlockD4Second κ K c₀' Cb)
    (hCb : 0 ≤ Cb)
    (hblock : ((k + 1 : ℕ) : ℝ) ^ 2 *
      epsW ν (R.corrTol n (m + 1) M₆) (t + Rs) (R.stripCap n (m + 1)) *
      (omegaW κ K (t + Rs) * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀')
    {z η' : ℝ} (zp : 0 < z) (hz : 8 * Cb ≤ z) (ep : 0 < η')
    (central : η' ≤ (standardArray (m + 1)).real
      {g | ∀ j, correlatedObservation A g j ≤ t - Rs})
    {bad : Set (Vec n)} (hb : ∀ w ∉ bad, w ∈ R.good x)
    {Xs Prest L₀ ic₀ Λ : ℝ} (hi : 0 ≤ ic₀)
    (hXs : ∀ s, |s - t| ≤ Rs → R.stripCost x s ≤ Xs)
    (hrest : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → ∀ A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ j l, ∑ a, A' j a * A' l a = liftCovG ν (R.boot x w) s j l) →
      exactRest ν d (R.boot x w) s (R.sieve c₀ x (R.boot x w)) k A'
        (liftErrC ν d (R.boot x w) s) ≤ Prest)
    (hLip : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs →
      |R.correction d k A B₀ lam c₀ x w s - R.correction d k A B₀ lam c₀ x w t| ≤ L₀ * |s - t|)
    (hic : ∀ w ∉ bad, |R.correction d k A B₀ lam c₀ x w t| / gt lam B₀ t ≤ ic₀)
    (hΛ : ∀ w ∉ bad, |RetainedFactoryG.originShift ν (R.parent x) A B₀ κX κY lam t κE κH w| ≤ Λ)
    (hΛ₀ : 0 ≤ Λ) (hX : 0 < Xs) (hPr : 0 ≤ Prest) (hL₀ : 0 ≤ L₀)
    (hslope : 4 * (L₀ + C₂ * (1 + Real.log (m + 1 : ℕ)) * ic₀) ≤ c)
    (hr₁ : Rs ≤ r₀) (hrate : rate n (m + 1) ≤ 1)
    {env : Fin (m + 1) → ℝ}
    (henv : MarkedTailEnvelope ν x (R.τ n (m + 1)) (t - Rs) bad env)
    (he : ∀ j, 0 ≤ env j)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hp : 0 < t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH)
    (hupper : t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH ≤ C * Real.sqrt (logSize n (m + 1)))
    {FIL : RQ n} (gIL : FIL.Good ν)
    (hIL : ∀ w ∉ bad, R.linError d k B₀ κX κY lam t c₀ κE κH x w ≤ FIL.eval w)
    {Em Edel Lip : ℝ} (H : ℝ → ℝ)
    (hfull : |maskCDF (sample ν n) (unmarkedSel R.cutoff x)
      (movedCols (R.parent x) 0 (betaF (R.parent x) B₀ lam t))
      (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) -
      gaussianMaxCDF A (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) -
      H (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH)| ≤ Em)
    (hmark : ∑ j ∈ univ.filter (fun j => j ∉ unmarkedSel R.cutoff x),
      (sample ν n).real {w | t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH <
        movedCols x 0 (betaF (R.parent x) B₀ lam t) w j} ≤ Edel)
    (hLipH : |H (t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH) - H t| ≤
      Lip * |h0F ν (R.parent x) A B₀ lam t κX κY κE κH|) :
    let F := R.factory data kp Kp hs hx hr ht hu fac pop reg hc hC₂ hr₀ hcentral
      hD1 hD2 hCb hblock zp hz ep central hb hi hXs hrest hLip hic hΛ
    let E := EW ν (t + Rs)
    let ω := omegaW κ K (t + Rs)
    let D := R.extraCost x A (t - Rs) (t + Rs) E ω Cb env
    let FXD := XDrq x c₀ (unmarkedSel R.cutoff x) A (t - Rs) E ω Cb
    let Fdel := delSumRQ x c₀ (R.originTail x (t - Rs) env)
    (∀ w ∉ bad, |RetainedFactoryG.originShift ν (R.parent x) A B₀ κX κY lam t κE κH w| +
      2 * (F.originWidth c w + delW ν x c₀ (t - Rs) w) / c ≤ Rs) →
    ∃ I : Fin (m + 1) → Finset (Fin n), ∀ v : ℝ,
      R.innerPrice F Em Edel C₂ Lip L c ε D FIL FXD Fdel I ≤ v →
      ∃ J : InnerIngredients ν x (gaussianMaxCDF A t) v, J.A = A ∧ J.t = t ∧ J.shift =
        H t - h0F ν (R.parent x) A B₀ lam t κX κY κE κH * gt lam B₀ t := by
  intro F E ω D FXD Fdel hrange
  have ht' : 0 ≤ t + Rs := by linarith
  have hω : 0 ≤ ω := omegaW_nonneg kp ht'
  have hE : 0 ≤ E := EW_nonneg ν ht'
  obtain ⟨gXD, gdel, hXD, hdel⟩ := R.deletion_bounds data hs hx hb ht
    (by linarith) henv he hrate A c₀ (t + Rs) hE hω hCb
  have hunit : ∀ j, ∑ l, A j l ^ 2 = 1 := by
    intro j
    simp only [sq, fac]
    simpa only [WildCountSupport.Specification.correl, sq] using (data.1.1 j).2.1
  have hD : 0 ≤ D := le_max_left _ _
  have hR : 0 ≤ F.R₀ := add_nonneg (add_nonneg hr hi) hΛ₀
  have hP : 0 ≤ F.Pe := by
    have h₆ : 0 ≤ M₆ := (integral_nonneg (f := fun y => y (0 : Fin (m + 1)) ^ 6)
      (μ := (P : Measure (Vec (m + 1)))) (fun y => by dsimp; positivity)).trans (data.2 0).2
    have := R.hh
    have hτ : 0 ≤ R.corrTol n (m + 1) M₆ := by
      unfold corrTol
      exact le_min (by norm_num) (by positivity)
    have hcap : 0 ≤ R.stripCap n (m + 1) :=
      mul_nonneg (by positivity) (R.leverage_pos n (m + 1)).le
    have heps : 0 ≤ epsW ν (R.corrTol n (m + 1) M₆) (t + Rs) (R.stripCap n (m + 1)) := by
      unfold epsW
      positivity
    change 0 ≤ Prest + 2 * (mgfPrice K z η' / z ^ (k + 1)) +
      epsW ν (R.corrTol n (m + 1) M₆) (t + Rs) (R.stripCap n (m + 1)) * ω *
        (2 * ((8 * Cb / z) ^ (k + 1) * mgfPrice K z η'))
    unfold mgfPrice
    positivity
  exact R.assemble data hs hx F reg pop hunit rfl hcentral hC₂ hc le_rfl
    hL₀ hR hX hP hslope hr₁ hrange hL hε hD hp hupper gIL gXD gdel
    (fun w => rfl) hIL hXD hdel H hfull hmark hLipH

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
