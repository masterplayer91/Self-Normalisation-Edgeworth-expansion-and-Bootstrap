import SelfNormalized.Section839Relative
import SelfNormalized.Section839TailFouBound
import SelfNormalized.Section839TailFouContour
set_option maxHeartbeats 4400000
open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {k : ℕ}

theorem smDens_exp_real_integrable (ρ : Ω → ℝ) (hρ : Measurable ρ) (X : Ω → Fin k → ℝ)
    (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0) (a : Fin k → ℝ)
    (hint : Integrable (fun x => |ρ x| * ∏ j, Real.exp (a j * X x j)) P) :
    Integrable (fun y => Real.exp (∑ j, a j * y j) * smDens P ρ X v y) := by
  have h := smDens_exp_integrable P ρ hρ X hX hv (fun j => (a j : ℂ)) (by simpa using hint)
  refine h.re.congr (ae_of_all _ fun y => ?_)
  simp only
  rw [show (∑ j, (a j : ℂ) * (y j : ℂ)) = ((∑ j, a j * y j : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact RCLike.ofReal_re _

end

open WildOrthantGeometry in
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


open WildOrthantGeometry in
/-- **Smoothed relative orthant comparison.** -/
theorem smoothed_orthant_comparison {k : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) [SFinite P₁] (P₂ : Measure Ω₂) [SFinite P₂]
    (ρ₁ : Ω₁ → ℝ) (hρ₁ : Measurable ρ₁) (hρ₁i : Integrable ρ₁ P₁)
    (X₁ : Ω₁ → Fin k → ℝ) (hX₁ : Measurable X₁)
    (ρ₂ : Ω₂ → ℝ) (hρ₂ : Measurable ρ₂) (hρ₂i : Integrable ρ₂ P₂)
    (X₂ : Ω₂ → Fin k → ℝ) (hX₂ : Measurable X₂) {v : ℝ≥0} (hv : v ≠ 0)
    (R H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, R i j = R j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * R = 1) {c B K κ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hlo : ∀ z, c * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ B * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil R z z ≤ K * (∑ i, (z i) ^ 2)) (hrlo : ∀ z, κ * (∑ i, (z i) ^ 2) ≤ bil R z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (Q : (Fin k → ℝ) → ℝ) (hRQ : ∀ a, bil R a a = Q a + v * ∑ j, a j ^ 2)
    (h₁ : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (fun x => |ρ₁ x| * ∏ j, Real.exp (a j * X₁ x j)) P₁)
    (h₂ : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (fun x => |ρ₂ x| * ∏ j, Real.exp (a j * X₂ x j)) P₂)
    (δ : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hT : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∀ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
          ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂‖ ≤
        Real.exp (Q a / 2) * δ a ξ)
    (hδ : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (fun ξ => δ a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))))
    (hδε : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∫ ξ, δ a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤ ε) :
    |(∫ y in orthant t, smDens P₁ ρ₁ X₁ v y) - (∫ y in orthant t, smDens P₂ ρ₂ X₂ v y)| ≤
      ε * (2 * Real.exp (K / 2) * Real.exp (1 + B / 2) * Real.sqrt (π / (c / 2))) ^ k *
        gaussianOrthantMass H t := by
  set f := smDens P₁ ρ₁ X₁ v
  set g := smDens P₂ ρ₂ X₂ v
  have tiltEq : ∀ (a : Fin k → ℝ) (y : EuclideanSpace ℝ (Fin k)),
      tilted ((WithLp.equiv 2 (Fin k → ℝ)).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y)) y =
      (fun y : Fin k → ℝ => ((Real.exp (∑ j, a j * y j) * (f y - g y) : ℝ) : ℂ))
        (WithLp.equiv 2 _ y) := fun a y => by
    simp only [tilted, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.equiv_symm_pi_apply, WithLp.equiv_pi_apply]
    congr 3
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) :=
    fun a ha => by
    have hv1 := smDens_exp_real_integrable P₁ ρ₁ hρ₁ X₁ hX₁ hv a (h₁ a ha)
    have hv2 := smDens_exp_real_integrable P₂ ρ₂ hρ₂ X₂ hX₂ hv a (h₂ a ha)
    have hG : Integrable (fun y : Fin k → ℝ => ((Real.exp (∑ j, a j * y j) * (f y - g y) : ℝ) : ℂ)) := by
      refine (hv1.sub hv2).ofReal.congr (ae_of_all _ fun y => ?_)
      simp only [Pi.sub_apply, f, g]; congr 1; exact (mul_sub _ _ _).symm
    have := (PiLp.volume_preserving_equiv (Fin k)).integrable_comp_emb
      (EuclideanSpace.measurableEquiv (Fin k)).measurableEmbedding |>.mpr hG
    refine this.congr (ae_of_all _ fun y => ?_)
    exact (tiltEq a y).symm
  have hFeq : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∀ ξ, 𝓕 (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) ξ =
      ((∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
        ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂) *
        ∏ j, Complex.exp (v * ((a j : ℂ) - 2 * π * ξ j * I) ^ 2 / 2) :=
    fun a ha ξ => fourier_smDens_diff P₁ P₂ ρ₁ hρ₁ X₁ hX₁ ρ₂ hρ₂ X₂ hX₂ hv a ξ (h₁ a ha) (h₂ a ha)
  have hFbound : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∀ ξ, ‖𝓕 (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) ξ‖ ≤
        Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2) *
          (δ a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := fun a ha ξ => by
    rw [hFeq a ha ξ, norm_mul, norm_smoothing_factor]
    have h0 : 0 ≤ Real.exp (v * (∑ j, a j ^ 2) / 2) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) :=
      by positivity
    calc _ ≤ Real.exp (Q a / 2) * δ a ξ * (Real.exp (v * (∑ j, a j ^ 2) / 2) *
          Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := mul_le_mul_of_nonneg_right (hT a ha ξ) h0
      _ = _ := by
          rw [show (Q a + v * ∑ j, a j ^ 2) / 2 = Q a / 2 + v * (∑ j, a j ^ 2) / 2 by ring,
            Real.exp_add]; ring
  refine relative_orthant_of_transforms R H rs hs hinv hc hB hK hκ hlo hhi hr hrlo t h ε ht hε f g
    (smDens_integrable P₁ ρ₁ hρ₁ hρ₁i X₁ hX₁ hv) (smDens_integrable P₂ ρ₂ hρ₂ hρ₂i X₂ hX₂ hv)
    (smDens_continuous P₁ ρ₁ hρ₁ hρ₁i X₁ hX₁ v) (smDens_continuous P₂ ρ₂ hρ₂ hρ₂i X₂ hX₂ v)
    hint (fun a ha => ?_) (fun a ha => ?_)
  · have hcont : Continuous (𝓕 (tilted ((WithLp.equiv 2 _).symm a)
        (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y)))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) (hint a ha)
    refine ((hδ a ha).const_mul (Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun ξ => hFbound a ha ξ)
  · rw [hRQ a]
    calc ∫ ξ, ‖𝓕 (tilted ((WithLp.equiv 2 _).symm a)
          (fun y : EuclideanSpace ℝ (Fin k) => f (WithLp.equiv 2 _ y) - g (WithLp.equiv 2 _ y))) ξ‖
        ≤ ∫ ξ, Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2) *
            (δ a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) :=
          integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
            ((hδ a ha).const_mul _) (ae_of_all _ fun ξ => hFbound a ha ξ)
      _ = Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2) *
            ∫ ξ, δ a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) := integral_const_mul _ _
      _ ≤ Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2) * ε :=
          mul_le_mul_of_nonneg_left (hδε a ha) (Real.exp_pos _).le
      _ = ε * Real.exp ((Q a + v * ∑ j, a j ^ 2) / 2) := mul_comm _ _

end Section811
end OrdinaryWildThreeHalves
