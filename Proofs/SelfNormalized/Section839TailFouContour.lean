import SelfNormalized.Section839TailFouTilt
import SelfNormalized.Section839RelativeSpectrum
set_option maxHeartbeats 3100000
open MeasureTheory Real Complex
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open WildOrthantGeometry in
/-- Transfer to `Vec k`: `toE` is the identification with `EuclideanSpace ℝ (Fin k)`. -/
theorem contour_of_transforms {k : ℕ} (f g : Vec k → ℝ) (R : Fin k → Fin k → ℝ) (ε : ℝ)
    (hc : Continuous f) (hgc : Continuous g) (A : Set (Vec k))
    (hint : ∀ a ∈ A, Integrable (tilted ((WithLp.equiv 2 _).symm a)
      (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))))
    (hFint : ∀ a ∈ A, Integrable (𝓕 (tilted ((WithLp.equiv 2 _).symm a)
      (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y)))))
    (transform : ∀ a ∈ A, ∫ ξ, ‖𝓕 (tilted ((WithLp.equiv 2 _).symm a)
      (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) ξ‖ ≤
        ε * Real.exp (bil R a a / 2)) :
    ∀ y : Vec k, ∀ a ∈ A, |f y - g y| ≤ ε * Real.exp (bil R a a / 2 - dot a y) := by
  intro y a ha
  set H := fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y)
  have Hc : Continuous H := by
    have : Continuous (WithLp.equiv 2 (Fin k → ℝ)) := PiLp.continuous_equiv 2 _
    exact (hc.comp this).sub (hgc.comp this)
  have pt := tilted_pointwise H ((WithLp.equiv 2 _).symm a) Hc (hint a ha) (hFint a ha)
    ((WithLp.equiv 2 _).symm y)
  have hin : ⟪(WithLp.equiv 2 (Fin k → ℝ)).symm a, (WithLp.equiv 2 (Fin k → ℝ)).symm y⟫ =
      dot a y := by
    simp [PiLp.inner_apply, dot, mul_comm]
  rw [hin] at pt
  have hH : H ((WithLp.equiv 2 _).symm y) = f y - g y := by simp [H]
  rw [hH] at pt
  calc |f y - g y| ≤ Real.exp (-dot a y) * (ε * Real.exp (bil R a a / 2)) :=
        pt.trans (mul_le_mul_of_nonneg_left (transform a ha) (Real.exp_pos _).le)
    _ = ε * Real.exp (bil R a a / 2 - dot a y) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

end Section811
end OrdinaryWildThreeHalves
