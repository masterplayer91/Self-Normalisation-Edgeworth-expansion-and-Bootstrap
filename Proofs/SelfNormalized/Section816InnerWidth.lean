/-
  The additional deletion price can be included in the row-quadratic
  majorant for the retained error. The canonical square-root correction of
  RetainedFactoryG.ofBlock is dominated using the same linearization width.
-/
import SelfNormalized.Section816InnerFactory
import SelfNormalized.Section814InnerAssemble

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

def addOrigin : RetainedFactoryG ν d y t k A B₀ κX κY lam (kfSel c₀ c₁ x) κE κH bad Rs c₀ :=
  { F with
    XD := fun w => F.XD w + XDfun ν c₁ x (t - Rs) w
    hXD := fun w => add_nonneg (F.hXD w) (XDfun_nonneg ν c₁ x (t - Rs) w)
    data := fun w hw s hs => by
      obtain ⟨H, h, hh⟩ := F.data w hw s hs
      exact ⟨H, h.trans (add_le_add le_rfl
        (le_add_of_nonneg_right (XDfun_nonneg ν c₁ x (t - Rs) w))), hh⟩ }

theorem addOrigin_eq (f : ℝ) (w : Vec n) :
    F.originWidth f w = F.addOrigin.E₁ (h0F ν y A B₀ lam t κX κY κE κH) f
      (liftSum 0 (betaF y B₀ lam t)) (delW ν x c₀ (t - Rs)) w := by
  simp only [originWidth, E₁, addOrigin, h0F, betaF]
  ring

/-- One common linearization width controls the linear remainder and
the random square correction. -/
def originRQ (f ε CXD : ℝ) (FIL FXD Fdel : RQ n) : RQ n :=
  E1rq F.Xs F.Pe F.K₀ (2 * h0F ν y A B₀ lam t κX κY κE κH ^ 2)
    (|gt lam B₀ t| + F.K₀ * F.R₀) (F.L₀ + F.K₀ * F.ic₀)
    (h0F ν y A B₀ lam t κX κY κE κH) f CXD (betaF y B₀ lam t) ε
    FIL FXD Fdel (icRQ (betaF y B₀ lam t) F.R₀ FIL)

theorem originRQ_good {f ε CXD : ℝ} {FIL FXD Fdel : RQ n} (hf : 0 < f) (hε : 0 < ε)
    (hCXD : 0 ≤ CXD) (hIL : FIL.Good ν) (hXD : FXD.Good ν) (hdel : Fdel.Good ν)
    (hL : 0 ≤ F.L₀) (hR : 0 ≤ F.R₀) (hX : 0 < F.Xs) (hP : 0 ≤ F.Pe) :
    (F.originRQ f ε CXD FIL FXD Fdel).Good ν := by
  have := F.hK₀
  have := F.hic₀
  exact E1rq_good F.weights _ hε hIL hXD hdel (icRQ_good F.weights _ hR hIL)
    F.hK₀ hf (by positivity) (by positivity) (by positivity)

theorem originRQ_bound {f ε CXD : ℝ} {FIL FXD Fdel : RQ n} (hf : 0 < f) (hε : 0 < ε)
    (hL : 0 ≤ F.L₀) (hR : 0 ≤ F.R₀)
    (hshape : ∀ w, F.icw w = Real.sqrt
      (originShift ν y A B₀ κX κY lam t κE κH w ^ 2 + 3 * F.R₀ * F.IL w))
    (hIL : ∀ w ∉ bad, F.IL w ≤ FIL.eval w)
    (hXD : ∀ w ∉ bad, F.XD w + XDfun ν c₁ x (t - Rs) w ≤ CXD + FXD.eval w)
    (hdel : ∀ w ∉ bad, delW ν x c₀ (t - Rs) w ≤ Fdel.eval w)
    (w : Vec n) (hw : w ∉ bad) :
    2 * (2 * (2 * F.originWidth f w / f)) ≤ (F.originRQ f ε CXD FIL FXD Fdel).eval w := by
  rw [F.addOrigin_eq]
  let z := h0F ν y A B₀ lam t κX κY κE κH
  let β := betaF y B₀ lam t
  have hic : ∀ v ∈ badᶜ, F.icw v ^ 2 ≤ 2 * z ^ 2 + (icRQ β F.R₀ FIL).eval v := by
    intro v hv
    rw [hshape]
    exact icw_sq_le_rq z β hR F.IL F.hIL badᶜ hIL v hv
  exact E1_le_rq F.addOrigin z f hf β (delW ν x c₀ (t - Rs)) hε F.hK₀ hR hL badᶜ
    hIL hXD hdel hic w hw

theorem deletionRQ_bound {f : ℝ} {Fdel : RQ n} (hf : 0 < f) (w : Vec n)
    (hdel : delW ν x c₀ (t - Rs) w ≤ Fdel.eval w) :
    2 * (2 * (2 * delW ν x c₀ (t - Rs) w / f)) ≤ (Fdel.smul (8 / f)).eval w := by
  rw [RQ.eval_smul (by positivity)]
  convert mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ 8 / f) using 1
  ring

end RetainedFactoryG
end Section811
end OrdinaryWildThreeHalves
