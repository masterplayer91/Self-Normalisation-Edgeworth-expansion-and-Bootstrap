/-
  §8.11, Lemma 8.11.2, "From a fitted transform to a relative orthant error".

  Instead of a complex contour shift, apply Fourier inversion to the exponentially tilted
  density difference `y ↦ e^{⟨a,y⟩}(f-g)(y)`: its Fourier transform is the difference of the two
  transforms at the complex frequency `a - 2πiξ`. Then
  * `tilted_pointwise`: `|h y| ≤ e^{-⟨a,y⟩} ∫ ‖𝓕(e^{⟨a,·⟩} h)‖` (Mathlib's Fourier inversion);
  * `contour_of_transforms`: on `Vec k`, an integrated transform comparison
    `∫ ‖𝓕(e^{⟨a,·⟩}(f-g))‖ ≤ ε e^{aᵀRa/2}` for every admissible tilt `a` gives the pointwise
    contour hypothesis of Debraj's `relative_density_orthant`;
  * `relative_orthant_of_transforms`: the relative Gaussian orthant error
    `|∫_O f - ∫_O g| ≤ ε C^k G_J(O)` (Lemma 8.1.4 integration of the tilted density comparison).
-/
import SelfNormalized.Section811Sieve

open MeasureTheory Real Complex
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The tilted function `y ↦ e^{⟨a,y⟩} h(y)` as a complex function. -/
def tilted (a : V) (h : V → ℝ) (y : V) : ℂ := ((Real.exp ⟪a, y⟫ * h y : ℝ) : ℂ)

/-- **Pointwise bound by tilted Fourier inversion.** -/
theorem tilted_pointwise (h : V → ℝ) (a : V) (hc : Continuous h)
    (hi : Integrable (tilted a h)) (hF : Integrable (𝓕 (tilted a h))) (y : V) :
    |h y| ≤ Real.exp (-⟪a, y⟫) * ∫ ξ, ‖𝓕 (tilted a h) ξ‖ := by
  have cont : Continuous (tilted a h) := by
    unfold tilted; fun_prop
  have inv := cont.fourier_inversion hi hF
  have hn : ‖tilted a h y‖ ≤ ∫ ξ, ‖𝓕 (tilted a h) ξ‖ := by
    have e2 : tilted a h y = 𝓕⁻ (𝓕 (tilted a h)) y := (congrFun inv y).symm
    rw [e2, Real.fourierIntegralInv]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm (E := ℂ) _ _ _ _ _
  have e : ‖tilted a h y‖ = Real.exp ⟪a, y⟫ * |h y| := by
    unfold tilted
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [e] at hn
  have hpos := Real.exp_pos ⟪a, y⟫
  calc |h y| = Real.exp (-⟪a, y⟫) * (Real.exp ⟪a, y⟫ * |h y|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

open SelfNormalized.GaussianOrthant in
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

open SelfNormalized.GaussianOrthant in
/-- **Fitted transform ⇒ relative orthant error.** Every tilt in the ball used by Lemma 8.1.4 has
an integrated transform comparison at relative accuracy `ε`; then the two orthant integrals
differ by at most `ε (2 e^{K/2} e^{1+B/2} √(π/(c/2)))^k G_J(O)`. -/
theorem relative_orthant_of_transforms {k : ℕ}
    (R H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, R i j = R j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * R = 1) {c B K κ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hlo : ∀ z, c * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ B * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil R z z ≤ K * (∑ i, (z i) ^ 2)) (hrlo : ∀ z, κ * (∑ i, (z i) ^ 2) ≤ bil R z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (f g : Vec k → ℝ) (hf : Integrable f) (hg : Integrable g) (hfc : Continuous f)
    (hgc : Continuous g)
    (hint : ∀ a : Vec k, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))))
    (hFint : ∀ a : Vec k, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (𝓕 (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y)))))
    (transform : ∀ a : Vec k, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∫ ξ, ‖𝓕 (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) ξ‖ ≤
        ε * Real.exp (bil R a a / 2)) :
    |(∫ y in orthant t, f y) - (∫ y in orthant t, g y)| ≤
      ε * (2 * Real.exp (K / 2) * Real.exp (1 + B / 2) * Real.sqrt (π / (c / 2))) ^ k *
        gaussianOrthantMass H t := by
  have cont := contour_of_transforms f g R ε hfc hgc
    {a | (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ))}
    hint hFint transform
  exact relative_density_orthant R H rs hs hinv hc hB hK hκ hlo hhi hr hrlo t h ε ht hε f g hf hg
    (fun y _ a ha => cont y a ha)

end Section811
end OrdinaryWildThreeHalves
