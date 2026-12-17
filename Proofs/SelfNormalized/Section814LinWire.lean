/-
  Wiring of the per-level linearization constants `LinConsts` of the retained factory.

  * the density is bounded below: `c₁ ≤ gt lam B₀ t` from the slope part of `GaussMaxRegular`
    (a function rising at rate `c₁` on the right has derivative at least `c₁`);
  * `LinConsts.build`: given the density-Lipschitz constant, the threshold-Lipschitz bound of the
    inner correction and the diagonal bound, the radius `R` is chosen as
    `|s − t| + |ic_t|/g + |h₀ + lin|`, which makes `hR`, `h1`, `h2` automatic.
-/
import SelfNormalized.Section814GaussReg
import SelfNormalized.Section814FactoryBlock

open Real MeasureTheory ProbabilityTheory Set Finset Filter Topology

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- A function rising at rate `c₁` to the right of `t` has derivative at least `c₁` at `t`. -/
theorem deriv_ge_of_slope (F : ℝ → ℝ) {g t c₁ r₀ : ℝ} (hF : HasDerivAt F g t) (hr : 0 < r₀)
    (hsl : ∀ δ, 0 ≤ δ → δ ≤ r₀ → F t + c₁ * δ ≤ F (t + δ)) : c₁ ≤ g := by
  by_contra hlt
  push_neg at hlt
  have hε : 0 < (c₁ - g) / 2 := by linarith
  have ho := hF.isLittleO.def hε
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨ρ, hρ, hball⟩ := ho
  set δ := min (ρ / 2) r₀
  have hδ0 : 0 < δ := lt_min (by linarith) hr
  have hδr : δ ≤ r₀ := min_le_right _ _
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := hball (y := t + δ)
    (by rw [Real.dist_eq, show t + δ - t = δ by ring, abs_of_pos hδ0]; exact hδρ)
  simp only [show t + δ - t = δ by ring, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hδ0] at h1
  have h2 := hsl δ hδ0.le hδr
  have := (abs_le.1 h1).2
  nlinarith

/-- **Density lower bound at central levels** from `GaussMaxRegular`. -/
theorem gt_ge_of_reg {κ K η c₁ C₂ r₀ : ℝ} (H : GaussMaxRegular κ K η c₁ C₂ r₀) (hr : 0 < r₀)
    {p : ℕ} [NeZero p] {A Bm : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} (hP : PopFactor κ K A Bm lam)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1) {t : ℝ} (ht1 : η / 2 ≤ gaussianMaxCDF A t)
    (ht2 : gaussianMaxCDF A t ≤ 1 - η / 2) : c₁ ≤ gt lam Bm t := by
  have hE := gaussMax_eq_Gt A Bm hP.1 hP.2.1
  refine deriv_ge_of_slope (Gt lam Bm) (Gt_hasDeriv hP.1 Bm t) hr fun δ h0 h1 => ?_
  have := ((H p A Bm lam hP hunit t ht1 ht2).1 δ h0 h1).1
  rw [hE] at this
  exact this

/-- **Assembly of `LinConsts`** with the canonical radius. -/
def LinConsts.build {m : ℕ} (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n)
    (s t : ℝ) (k : ℕ) (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ) (L K : ℝ) (hK : 0 ≤ K)
    (hD : ∀ R, DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hC : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) s -
      innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| ≤ L * |s - t|)
    (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    LinConsts ν d x w s t k A B₀ κX κY lam c κE κH where
  L := L
  K := K
  R := |s - t| + |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t + |linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w|
  hK := hK
  hD := hD _
  hf := hf
  hR := le_add_of_nonneg_right (abs_nonneg _)
  hC := hC
  he := he
  h1 := by
    have h := abs_add (s - t) (innerCdG ν d (resample x w) c lam k B₀
      (liftDelta ν (resample x w) A) t / gt lam B₀ t)
    rw [abs_div, abs_of_pos hf] at h
    rw [show s + innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t /
      gt lam B₀ t - t = s - t + innerCdG ν d (resample x w) c lam k B₀
        (liftDelta ν (resample x w) A) t / gt lam B₀ t by ring]
    exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
  h2 := by
    set h := linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w with hh
    have e : s + h - t = (s - t) + h := by ring
    rw [e]
    have : 0 ≤ |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t := div_nonneg (abs_nonneg _) hf.le
    have := abs_add (s - t) h
    linarith

/-- The canonical radius is bounded by `Rs + ic₀ + Λ` when `|s − t| ≤ Rs`, the inner correction
is at most `ic₀`, and the linear part at most `Λ`. -/
theorem LinConsts.build_R_le {m : ℕ} (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1))
    (w : Vec n) (s t : ℝ) (k : ℕ) (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ) (L K : ℝ) (hK : 0 ≤ K)
    (hD : ∀ R, DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hC : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) s -
      innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| ≤ L * |s - t|)
    (he : ∀ j, |eW x w j j| ≤ 1 / 2) {Rs ic₀ Λ : ℝ} (hs : |s - t| ≤ Rs)
    (hic : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t ≤ ic₀)
    (hΛ : |linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w| ≤ Λ) :
    (LinConsts.build ν d x w s t k A B₀ κX κY lam c κE κH L K hK hD hf hC he).R ≤ Rs + ic₀ + Λ := by
  show _ + _ + _ ≤ _
  linarith

end Section811
end OrdinaryWildThreeHalves
