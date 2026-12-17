/-
  §8.11, the frequency integral of the lifted-vs-Edgeworth transform difference.
  * `gauss_euclid_integral`: `∫ e^{-2π²v‖ξ‖²} dξ = (2πv)^{-k/2}` in the form `(π/(2π²v))^{k/2}`;
  * `lift_edge_L1`: splitting at `‖ξ‖ ≤ r`,
    `∫ ‖T_lift - T_edge‖ e^{-2π²v‖ξ‖²} ≤ e^{qf(a)/2} (err(b) (π/(2π²v))^{k/2} + ∫_{‖ξ‖>r} F e^{-2π²v‖ξ‖²})`,
    where the low band uses `low_band_pointwise` and `F` is any envelope of `‖T_lift‖ + ‖T_edge‖`
    on the high band (supplied by `vector_damping`/`vector_trivial`/`edge_transform_norm`).
-/
import SelfNormalized.Section811Profile

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gauss_euclid_integral {k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ ξ : EuclideanSpace ℝ (Fin k), Real.exp (-(c * ‖ξ‖ ^ 2)) = (π / c) ^ ((k : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin k)) hc
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]; congr 1; funext ξ; ring_nf

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- **Three-band bound** for the lifted vector against the Edgeworth measure. -/
theorem lift_edge_L1 (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ}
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
            (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) +
          ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  set E := Real.exp (qf (liftCov ν A R) a / 2)
  set err := ((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have herr : 0 ≤ err := by
    have : 0 ≤ ∑ i, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hint := transform_diff_L1 (sample ν n)
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => (1 : ℝ)) measurable_const (liftVec A R) (liftVec_measurable A R)
    (edgeρ ν) (edgeρ_measurable ν) (gaussVec ν A R) (gaussVec_measurable ν A R) hv a
    (by simpa using liftVec_exp_integrable weights A R a) (edge_exp_integrable A R a)
  refine (band_integral_split (Metric.closedBall 0 r) measurableSet_closedBall _
    (fun ξ => E * err * G ξ) (fun ξ => E * (F ξ * G ξ)) hint
    (hGi.const_mul _).integrableOn (hF.const_mul E) (fun ξ hξ => ?_) (fun ξ hξ => ?_)).trans ?_
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact low_band_pointwise weights hB A R a ξ b hb
      (hsb ξ (by simpa using Metric.mem_closedBall.mp hξ)) hsmall
  · have hr : r < ‖ξ‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    calc _ ≤ (E * F ξ) * G ξ :=
          mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (hhigh ξ hr)) (Real.exp_pos _).le
      _ = E * (F ξ * G ξ) := by ring
  · have i1 : ∫ ξ in Metric.closedBall 0 r, E * err * G ξ =
        E * err * ∫ ξ in Metric.closedBall 0 r, G ξ := integral_mul_left _ _
    have i2 : ∫ ξ in (Metric.closedBall 0 r)ᶜ, E * (F ξ * G ξ) =
        E * ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ := integral_mul_left _ _
    have hS : ∫ ξ in Metric.closedBall 0 r, G ξ ≤ (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) := by
      rw [← gauss_euclid_integral hv']
      exact setIntegral_le_integral hGi (ae_of_all _ fun ξ => (Real.exp_pos _).le)
    rw [i1, i2]
    have hE : 0 ≤ E * err := mul_nonneg (Real.exp_pos _).le herr
    have := mul_le_mul_of_nonneg_left hS hE
    show _ ≤ E * (err * _ + ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ)
    nlinarith

end Section811
end OrdinaryWildThreeHalves
