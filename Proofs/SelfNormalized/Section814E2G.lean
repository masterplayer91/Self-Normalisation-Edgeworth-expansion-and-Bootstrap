/-
  Means and the deletion field for the general-selector retained factory (copies of
  Section814E2's `RetainedFactory` lemmas).
-/
import SelfNormalized.Section814E1G
import SelfNormalized.Section814E2

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

namespace RetainedFactoryG

variable {n m : ℕ} {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ} {k : ℕ}
  {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ} {bad : Set (Vec n)}
  {Rs c₀ : ℝ}

theorem E₁_nonneg (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {h₀ f₀ : ℝ}
    (hf : 0 < f₀) (lin E₂ : Vec n → ℝ) (hL₀ : 0 ≤ F.L₀) (hXs : 0 ≤ F.Xs) (hPe : 0 ≤ F.Pe)
    (hR₀ : 0 ≤ F.R₀) (hE₂ : ∀ w, 0 ≤ E₂ w) (w : Vec n) : 0 ≤ F.E₁ h₀ f₀ lin E₂ w := by
  unfold E₁
  have := F.hIL w; have := F.hK₀; have := F.hic₀; have := hE₂ w; have := F.hXD w
  have := F.hicw w
  have : 0 ≤ 2 * E₂ w / f₀ := div_nonneg (by linarith) hf.le
  positivity

theorem E₁_integrable (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {h₀ f₀ : ℝ}
    (lin E₂ : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) (hE₂ : Integrable E₂ (sample ν n))
    (hXD : Integrable F.XD (sample ν n)) (hic : Integrable (fun w => F.icw w ^ 2) (sample ν n)) :
    Integrable (F.E₁ h₀ f₀ lin E₂) (sample ν n) := by
  unfold E₁
  refine Integrable.const_mul ?_ 2
  have e : (fun w => F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w +
      (F.L₀ + F.K₀ * F.ic₀) * (|h₀ + lin w| + 2 * E₂ w / f₀)) = fun w =>
      (F.Xs + F.Pe + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w +
      (F.L₀ + F.K₀ * F.ic₀) * (|h₀ + lin w| + 2 * E₂ w / f₀)) + F.XD w := by funext w; ring
  rw [e]
  refine Integrable.add ?_ hXD
  refine ((((integrable_const _).add (hic.const_mul _))).add (hIL.const_mul _)).add ?_
  exact (hlin.add ((hE₂.const_mul 2).div_const f₀)).const_mul _

/-- **Mean of `E₁`.** -/
theorem E₁_mean (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {h₀ f₀ : ℝ}
    (lin E₂ : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) (hE₂ : Integrable E₂ (sample ν n))
    (hXD : Integrable F.XD (sample ν n)) (hic : Integrable (fun w => F.icw w ^ 2) (sample ν n)) :
    ∫ w, F.E₁ h₀ f₀ lin E₂ w ∂(sample ν n) =
      2 * (F.Xs + (F.Pe + ∫ w, F.XD w ∂(sample ν n)) + F.K₀ * ∫ w, F.icw w ^ 2 ∂(sample ν n) +
        (|gt lam B₀ t| + F.K₀ * F.R₀) * ∫ w, F.IL w ∂(sample ν n) +
        (F.L₀ + F.K₀ * F.ic₀) * ((∫ w, |h₀ + lin w| ∂(sample ν n)) +
          2 * (∫ w, E₂ w ∂(sample ν n)) / f₀)) := by
  set base : Vec n → ℝ := fun w => F.Xs + F.Pe +
    (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w + (F.L₀ + F.K₀ * F.ic₀) * (|h₀ + lin w| + 2 * E₂ w / f₀)
  have ib : Integrable base (sample ν n) :=
    ((integrable_const _).add (hIL.const_mul _)).add
      ((hlin.add ((hE₂.const_mul 2).div_const f₀)).const_mul _)
  have e : F.E₁ h₀ f₀ lin E₂ = fun w => 2 * base w + 2 * F.XD w + 2 * (F.K₀ * F.icw w ^ 2) := by
    funext w; unfold E₁; simp only [base]; ring
  have hb : ∫ w, base w ∂(sample ν n) = F.Xs + F.Pe +
      (|gt lam B₀ t| + F.K₀ * F.R₀) * ∫ w, F.IL w ∂(sample ν n) +
      (F.L₀ + F.K₀ * F.ic₀) * ((∫ w, |h₀ + lin w| ∂(sample ν n)) + 2 * (∫ w, E₂ w ∂(sample ν n)) / f₀) := by
    simp only [base]
    rw [integral_add, integral_add, integral_const, integral_const_mul,
      integral_const_mul, integral_add, integral_div, integral_const_mul]
    · simp [measureReal_univ_eq_one]
    · exact hlin
    · exact (hE₂.const_mul 2).div_const f₀
    · exact integrable_const _
    · exact hIL.const_mul _
    · exact (integrable_const _).add (hIL.const_mul _)
    · exact (hlin.add ((hE₂.const_mul 2).div_const f₀)).const_mul _
  have i1 : Integrable (fun w => 2 * base w + 2 * F.XD w) (sample ν n) :=
    (ib.const_mul 2).add (hXD.const_mul 2)
  have i2 : Integrable (fun w => 2 * (F.K₀ * F.icw w ^ 2)) (sample ν n) :=
    (hic.const_mul _).const_mul 2
  have s1 := integral_add i1 i2
  have s2 := integral_add (ib.const_mul 2) (hXD.const_mul 2)
  simp only [Pi.add_apply] at s1 s2
  rw [e, s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hb]
  ring

/-- **The `deletion` field** with `E₂ = delW ν x c₀ (t - Rs)`, at both levels of `InnerLinData`. -/
theorem deletion_field (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {f₀ : ℝ}
    (hf : 0 < f₀) (h₀ : ℝ) (lin E₁ : Vec n → ℝ) (hE : ∀ w ∉ bad, 0 ≤ E₁ w)
    (hrange : ∀ w ∉ bad, |h₀ + lin w| +
      2 * (E₁ w + delW ν x c₀ (t - Rs) w) / f₀ ≤ Rs) :
    ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + lin w) + 2 * (E₁ w + delW ν x c₀ (t - Rs) w) / f₀,
      t - (h₀ + lin w) - 2 * (E₁ w + delW ν x c₀ (t - Rs) w) / f₀} : Set ℝ),
    |retainedFitCDF ν c₀ (resample x w) s - fitCDF ν (resample x w) s| ≤
      delW ν x c₀ (t - Rs) w := by
  intro w hw s hs
  have h0 : 0 ≤ E₁ w + delW ν x c₀ (t - Rs) w := add_nonneg (hE w hw) (delW_nonneg _ _ _ _ _)
  have hd := (level_dist h0 hf hs).trans (hrange w hw)
  refine deletion_delW ν x c₀ (t - Rs) w ?_
  have := (abs_le.mp hd).1
  linarith

/-- **The crossing integrals** of `inner_crossing_full` for `E₁` from a factory and `E₂ = delW`. -/
theorem crossing_means (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {h₀ f₀ : ℝ}
    (hf : 0 < f₀) (lin : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) {ILm linm : ℝ}
    (hILm : ∫ w, F.IL w ∂(sample ν n) ≤ ILm) (hlinm : ∫ w, |h₀ + lin w| ∂(sample ν n) ≤ linm)
    (hR₀ : 0 ≤ F.R₀) (hL₀ : 0 ≤ F.L₀) {Dm : ℝ} (hXD : Integrable F.XD (sample ν n)) {XDm : ℝ}
    (hXDm : ∫ w, F.XD w ∂(sample ν n) ≤ XDm)
    (hD : ∫ w, delW ν x c₀ (t - Rs) w ∂(sample ν n) ≤ Dm)
    (hic : Integrable (fun w => F.icw w ^ 2) (sample ν n)) {ICm : ℝ}
    (hICm : ∫ w, F.icw w ^ 2 ∂(sample ν n) ≤ ICm) :
    (∫ w, 2 * (2 * F.E₁ h₀ f₀ lin (delW ν x c₀ (t - Rs)) w / f₀) ∂(sample ν n)) +
        ∫ w, 2 * (2 * delW ν x c₀ (t - Rs) w / f₀) ∂(sample ν n) ≤
      4 / f₀ * (2 * (F.Xs + (F.Pe + XDm) + F.K₀ * ICm + (|gt lam B₀ t| + F.K₀ * F.R₀) * ILm +
          (F.L₀ + F.K₀ * F.ic₀) * (linm + 2 * Dm / f₀)) + Dm) := by
  have hE₂ := delW_integrable ν x c₀ (t - Rs)
  have hE₁ := F.E₁_integrable (h₀ := h₀) (f₀ := f₀) lin _ hIL hlin hE₂ hXD hic
  have e1 : ∫ w, 2 * (2 * F.E₁ h₀ f₀ lin (delW ν x c₀ (t - Rs)) w / f₀) ∂(sample ν n) =
      4 / f₀ * ∫ w, F.E₁ h₀ f₀ lin (delW ν x c₀ (t - Rs)) w ∂(sample ν n) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  have e2 : ∫ w, 2 * (2 * delW ν x c₀ (t - Rs) w / f₀) ∂(sample ν n) =
      4 / f₀ * ∫ w, delW ν x c₀ (t - Rs) w ∂(sample ν n) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [e1, e2, F.E₁_mean lin _ hIL hlin hE₂ hXD hic, ← mul_add]
  have hq : 0 < 4 / f₀ := by positivity
  apply mul_le_mul_of_nonneg_left _ hq.le
  have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg F.hK₀ F.hic₀)
  have hG : 0 ≤ |gt lam B₀ t| + F.K₀ * F.R₀ := add_nonneg (abs_nonneg _) (mul_nonneg F.hK₀ hR₀)
  have t1 := mul_le_mul_of_nonneg_left hILm hG
  have t2 : 2 * (∫ w, delW ν x c₀ (t - Rs) w ∂(sample ν n)) / f₀ ≤ 2 * Dm / f₀ :=
    div_le_div_of_nonneg_right (by linarith) hf.le
  have t3 := mul_le_mul_of_nonneg_left (add_le_add hlinm t2) ha
  have t4 := mul_le_mul_of_nonneg_left hICm F.hK₀
  linarith

end RetainedFactoryG

end Section811
end OrdinaryWildThreeHalves
