/-
  §8.12, the threshold shift: a first-order rank perturbation `C` of a smooth target `G` is moved
  into the threshold, `G(s) + C = G(s + h) + O(K|h|(|s - t| + |h|))` with `h = C / G'(t)`.
-/
import SelfNormalized.Section812CovLin

open Real Set

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- First-order Taylor with a Lipschitz-at-`t` derivative. -/
theorem shift_taylor {G g : ℝ → ℝ} {t K : ℝ} (hK : 0 ≤ K) (hG : ∀ x, HasDerivAt G (g x) x)
    (hg : ∀ x, |g x - g t| ≤ K * |x - t|) (s h : ℝ) :
    |G (s + h) - G s - h * g t| ≤ K * (|s - t| + |h|) * |h| := by
  set φ : ℝ → ℝ := fun x => G x - g t * x
  have hφ : ∀ x, HasDerivAt φ (g x - g t) x := fun x => by
    simpa using (hG x).sub ((hasDerivAt_id x).const_mul (g t))
  have hb : ∀ x ∈ uIcc s (s + h), ‖g x - g t‖ ≤ K * (|s - t| + |h|) := fun x hx => by
    rw [Real.norm_eq_abs]
    refine (hg x).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have : |x - s| ≤ |h| := by
      have := Set.abs_sub_left_of_mem_uIcc hx
      simpa using this
    calc |x - t| = |(x - s) + (s - t)| := by ring_nf
      _ ≤ |x - s| + |s - t| := abs_add _ _
      _ ≤ _ := by linarith
  have := (convex_uIcc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (fun x _ => (hφ x).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simp only [φ, Real.norm_eq_abs] at this
  calc |G (s + h) - G s - h * g t| = |G (s + h) - g t * (s + h) - (G s - g t * s)| := by ring_nf
    _ ≤ K * (|s - t| + |h|) * |s + h - s| := this
    _ = _ := by ring_nf

/-- **Moving a rank perturbation into the threshold.** With `h = C / f`, `f = G'(t) > 0`. -/
theorem shift_match {G g : ℝ → ℝ} {t K C : ℝ} (hK : 0 ≤ K) (hG : ∀ x, HasDerivAt G (g x) x)
    (hg : ∀ x, |g x - g t| ≤ K * |x - t|) (hf : 0 < g t) (s : ℝ) :
    |G s + C - G (s + C / g t)| ≤ K * (|s - t| + |C| / g t) * (|C| / g t) := by
  have := shift_taylor hK hG hg s (C / g t)
  rw [abs_div, abs_of_pos hf] at this
  rw [show G s + C - G (s + C / g t) = -(G (s + C / g t) - G s - C / g t * g t) by
    field_simp; ring, abs_neg]
  exact this

end Section811
end OrdinaryWildThreeHalves
