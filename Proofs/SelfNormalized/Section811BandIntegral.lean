/-
  §8.11, the explicit frequency integral for the lifted vector against the Edgeworth measure.
  `lift_edge_L1_explicit`: on the low band `‖ξ‖ ≤ r` (Edgeworth error `err(b)`), the middle band
  `r < ‖ξ‖ ≤ r₂` (Gram damping `e^{-cg‖ξ‖²}`), the top band `‖ξ‖ > r₂` (trivial bound, killed by the
  smoothing factor `e^{-2π²v‖ξ‖²}`), and the Edgeworth envelope `e^{-π²λ‖ξ‖²}` on `‖ξ‖ > r`:
    `∫ ‖T_lift - T_edge‖ e^{-2π²v‖ξ‖²} ≤ e^{qf(a)/2} ε`, with
    `ε = err(b)(π/(2π²v))^{k/2} + K_mid e^{-cgr²/2}(2π/(cg))^{k/2}
        + K_top e^{-π²vr₂²}(1/(πv))^{k/2} + K_e e^{-π²λr²/2}(2/(πλ))^{k/2}`.
-/
import SelfNormalized.Section811LiftEnvelope

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gauss_le_one {k : ℕ} {v : ℝ≥0} (ξ : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem tail_mul_smoothing {k : ℕ} {v : ℝ≥0} {c K r : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        K * Real.exp (-(c * ‖ξ‖ ^ 2)) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      K * (Real.exp (-(c * r ^ 2 / 2)) * (π / (c / 2)) ^ ((k : ℝ) / 2)) := by
  have i1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      K * Real.exp (-(c * ‖ξ‖ ^ 2)) * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) :=
    ((gauss_euclid_integrable hc).const_mul K).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  refine (setIntegral_mono_on i1.integrableOn
    ((gauss_euclid_integrable hc).const_mul K).integrableOn measurableSet_closedBall.compl
    fun ξ _ => mul_le_of_le_one_right (by positivity) (gauss_le_one ξ)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gauss_tail hc hr) hK

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- **Explicit three-band frequency integral.** -/
theorem lift_edge_L1_explicit (weights : weightClass ν B) (hB : 0 ≤ B) {T c v₀ u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hαT : ∀ i, |∑ j, a j * A j i| ≤ T) (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1)
    {r r₂ g lam β₀ β₁ : ℝ} (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) (hg : 0 < c * g) (hlam : 0 < lam)
    (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁)
    (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4) (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1)
    (hsb : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hδ : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r₂ → ∀ i,
      |∑ j, (-(2 * π * ξ j)) * R j i| ≤ v₀)
    (hβ : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r₂ → ∀ i,
      (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ u₁ ^ 2)
    (hgram : ∀ ξ : EuclideanSpace ℝ (Fin k),
      g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (liftVec A R w j : ℂ)) ∂sample ν n) -
          ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) *
            (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) +
          ((tiltExcess ν B A R a *
            Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
              Real.exp (c * u₁ ^ 2))) *
            (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) +
          (tiltExcess ν B A R a * Real.exp ((∑ i, |∑ j, a j * R j i|) * (B ^ 2 + 1))) *
            (Real.exp (-(2 * π ^ 2 * v * r₂ ^ 2 / 2)) * (π / (2 * π ^ 2 * v / 2)) ^ ((k : ℝ) / 2)) +
          (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))) *
            (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)))) := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : 0 < π ^ 2 * lam := by positivity
  set Km := tiltExcess ν B A R a *
    Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))
  set Kt := tiltExcess ν B A R a * Real.exp ((∑ i, |∑ j, a j * R j i|) * (B ^ 2 + 1))
  set Ke := 1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))
  have hKm : 0 ≤ Km := by unfold Km tiltExcess; positivity
  have hKt : 0 ≤ Kt := by unfold Kt tiltExcess; positivity
  have hKe : 0 ≤ Ke := by unfold Ke; positivity
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  set top : EuclideanSpace ℝ (Fin k) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r₂)ᶜ.indicator fun _ => Kt
  set F : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ =>
    Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) + top ξ + Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have topG : Integrable (fun ξ => top ξ * G ξ) := by
    refine (hGi.const_mul Kt).mono'
      ((((measurable_const.indicator measurableSet_closedBall.compl)).mul
        (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
    have h0 : 0 ≤ top ξ := Set.indicator_nonneg (fun _ _ => hKt) ξ
    have h1 : top ξ ≤ Kt := Set.indicator_le_self' (fun _ _ => hKt) ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have midG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hg).const_mul Km).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have edgG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hl').const_mul Ke).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have FG : ∀ ξ, F ξ * G ξ = Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ + top ξ * G ξ +
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ := fun ξ => by simp only [F]; ring
  have FGi : Integrable (fun ξ => F ξ * G ξ) := by
    simp_rw [FG]; exact (midG.add topG).add edgG
  refine (lift_edge_L1 weights hB A R a hv b hb hsmall hsb F FGi.integrableOn
    (fun ξ hξ => ?_)).trans ?_
  · -- pointwise envelope on the high band
    have hE := edge_envelope weights hB A R a hlam h0 h1 hqf ξ (hlin ξ)
    have hT1 : ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n‖ ≤
        Real.exp (qf (liftCov ν A R) a / 2) * (Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) + top ξ) := by
      by_cases h2 : ‖ξ‖ ≤ r₂
      · have htop : top ξ = 0 := Set.indicator_of_not_mem (by simpa using h2) _
        rw [htop, add_zero]
        exact lift_mid_envelope weights hB hc hdamp A R a hαT hα ξ (hδ ξ h2) (hβ ξ h2) (hgram ξ)
      · have htop : top ξ = Kt := Set.indicator_of_mem (by simpa using h2) _
        rw [htop]
        refine (lift_top_envelope weights A R a hα ξ).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        have : 0 ≤ Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) := by positivity
        exact le_add_of_nonneg_left this
    calc _ ≤ Real.exp (qf (liftCov ν A R) a / 2) * (Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) + top ξ) +
          Real.exp (qf (liftCov ν A R) a / 2) * (Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) :=
          add_le_add hT1 hE
      _ = _ := by simp only [F]; ring
  · refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (Real.exp_pos _).le
    have e : ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ =
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) +
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, top ξ * G ξ) +
        ∫ ξ in (Metric.closedBall 0 r)ᶜ, Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ := by
      simp_rw [FG]
      have hab : IntegrableOn (fun ξ => Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ + top ξ * G ξ)
          (Metric.closedBall 0 r)ᶜ := (midG.add topG).integrableOn
      rw [integral_add hab edgG.integrableOn, integral_add midG.integrableOn topG.integrableOn]
    show ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ ≤ _
    rw [e]
    have b1 := tail_mul_smoothing (k := k) (v := v) hg hKm hr
    have b3 := tail_mul_smoothing (k := k) (v := v) hl' hKe hr
    have b2 : ∫ ξ in (Metric.closedBall 0 r)ᶜ, top ξ * G ξ ≤
        Kt * (Real.exp (-(2 * π ^ 2 * v * r₂ ^ 2 / 2)) *
          (π / (2 * π ^ 2 * v / 2)) ^ ((k : ℝ) / 2)) := by
      refine (setIntegral_le_integral topG (ae_of_all _ fun ξ =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => hKt) ξ) (Real.exp_pos _).le)).trans ?_
      have : (fun ξ => top ξ * G ξ) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r₂)ᶜ.indicator (fun ξ => Kt * G ξ) := by
        funext ξ; simp only [top]
        by_cases h : ξ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r₂)ᶜ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h, zero_mul]
      rw [this, integral_indicator measurableSet_closedBall.compl, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gauss_tail hv' hr₂) hKt
    linarith

end Section811
end OrdinaryWildThreeHalves
