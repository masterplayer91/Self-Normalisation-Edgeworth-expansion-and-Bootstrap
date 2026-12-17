/-
  §8.11, Lemma 8.11.2 with the Gaussian decay kept on the low band.
  * `euclid_norm_sq`: `‖ξ‖² = Σ ξⱼ²`;
  * `low_band_decay`: on the low band
    `‖T_lift − T_edge‖ ≤ e^{qf(a)/2} e^{−2π² λ ‖ξ‖²} err(b)` when `qf ≥ λ‖·‖²`;
  * `lift_edge_L1_sharp`: the low-band contribution is `err(b) (π/(2π²λ))^{k/2}`, independent of
    the smoothing variance `v` (the old bound carried `v^{-k/2}`).
-/
import SelfNormalized.Section811BandIntegral

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem low_band_decay (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin k)) (b : Fin n → ℝ)
    (hb : ∀ i, b i ≤ 1 / 4) {lam : ℝ}
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hsb : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (liftVec A R w j : ℂ)) ∂sample ν n) -
        ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (gaussVec ν A R x j : ℂ))
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * ‖ξ‖ ^ 2)) *
        (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) := by
  rw [lift_transform_eq, gaussVec_transform weights hB A R, ← edgeworth_vector weights hB]
  refine (transform_comparison weights hB A R _ b hb hsb hsmall).trans ?_
  have e : ∀ j, (a j : ℂ) - 2 * π * ξ j * I = (a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I :=
    fun j => by push_cast; ring
  simp_rw [e]
  rw [norm_gauss_part weights hB]
  have err0 : 0 ≤ ((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4 := by
    have : 0 ≤ ∑ i, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    positivity
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) err0
  have h := hqf (fun j => -(2 * π * ξ j))
  have hs : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]; congr 1; funext j; ring
  rw [hs] at h
  linarith

/-- **Three-band bound with the Gaussian low band.** -/
theorem lift_edge_L1_sharp (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r lam : ℝ} (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4) (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1)
    (hsb : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hF : IntegrableOn (fun ξ => F ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)))
      (Metric.closedBall 0 r)ᶜ)
    (hhigh : ∀ ξ : EuclideanSpace ℝ (Fin k), r < ‖ξ‖ →
      ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (liftVec A R w j : ℂ)) ∂sample ν n‖ +
        ‖∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (gaussVec ν A R x j : ℂ))
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
        Real.exp (qf (liftCov ν A R) a / 2) * F ξ) :
    ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (liftVec A R w j : ℂ)) ∂sample ν n) -
          ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) *
            (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
          ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : (0 : ℝ) < 2 * π ^ 2 * lam := by positivity
  set E := Real.exp (qf (liftCov ν A R) a / 2)
  set err := ((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  set Gl : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * lam * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have hGl : Integrable Gl := gauss_euclid_integrable hl'
  have herr : 0 ≤ err := by
    have : 0 ≤ ∑ i, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hint := transform_diff_L1 (sample ν n)
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => (1 : ℝ)) measurable_const (liftVec A R) (liftVec_measurable A R)
    (edgeρ ν) (edgeρ_measurable ν) (gaussVec ν A R) (gaussVec_measurable ν A R) hv a
    (by simpa using liftVec_exp_integrable weights A R a) (edge_exp_integrable A R a)
  refine (band_integral_split (Metric.closedBall 0 r) measurableSet_closedBall _
    (fun ξ => E * err * Gl ξ) (fun ξ => E * (F ξ * G ξ)) hint
    (hGl.const_mul _).integrableOn (hF.const_mul E) (fun ξ hξ => ?_) (fun ξ hξ => ?_)).trans ?_
  · have h1 := low_band_decay weights hB A R a ξ b hb hqf
      (hsb ξ (by simpa using Metric.mem_closedBall.mp hξ)) hsmall
    calc _ ≤ (E * Gl ξ * err) * G ξ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (E * Gl ξ * err) * 1 :=
          mul_le_mul_of_nonneg_left (gauss_le_one ξ) (by positivity)
      _ = E * err * Gl ξ := by ring
  · have hr : r < ‖ξ‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    calc _ ≤ (E * F ξ) * G ξ :=
          mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (hhigh ξ hr)) (Real.exp_pos _).le
      _ = E * (F ξ * G ξ) := by ring
  · have i1 : ∫ ξ in Metric.closedBall 0 r, E * err * Gl ξ =
        E * err * ∫ ξ in Metric.closedBall 0 r, Gl ξ := integral_const_mul _ _
    have i2 : ∫ ξ in (Metric.closedBall 0 r)ᶜ, E * (F ξ * G ξ) =
        E * ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ := integral_const_mul _ _
    have hS : ∫ ξ in Metric.closedBall 0 r, Gl ξ ≤ (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) := by
      rw [← gauss_euclid_integral hl']
      exact setIntegral_le_integral hGl (ae_of_all _ fun ξ => (Real.exp_pos _).le)
    rw [i1, i2]
    have hE : 0 ≤ E * err := mul_nonneg (Real.exp_pos _).le herr
    have := mul_le_mul_of_nonneg_left hS hE
    show _ ≤ E * (err * _ + ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ)
    nlinarith

end Section811
end OrdinaryWildThreeHalves
