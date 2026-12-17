/-
  §8.11, Lemma 8.11.2 for one intersection against the **order-`d`** Edgeworth weight `edgeρd`.
  Same band structure as `Section811SharpLift`/`Section811SharpColumns`; the low-band error is
  `e^{Σb³/6}(e^{Σ((b³/6+b⁴)²+b⁴)} − 1) + e^{θΣb³/6}/θ^{d+1}` (no `(Σb³)²` term), and the
  Edgeworth envelope constant is `e(1 + nK)^d`.
-/
import SelfNormalized.Section811OrderDEnv
import SelfNormalized.Section811SharpColumns

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem edgeρd_integrable (d : ℕ) {n : ℕ} :
    Integrable (edgeρd ν d) (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := edge_exp_integrable_d (ν := ν) d (k := 0) (n := n) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  exact h.mono' (edgeρd_measurable ν d).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs])


theorem errd_nonneg {d : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) {n : ℕ} (b : Fin n → ℝ) :
    0 ≤ Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) +
      Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1) := by
  have h0 : 0 ≤ ∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h1 : 0 ≤ Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1 := by
    linarith [Real.one_le_exp h0]
  have hθ0 : 0 < θ := by linarith
  positivity

theorem low_band_decay_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin k)) (b : Fin n → ℝ)
    (hb : ∀ i, b i ≤ 1 / 4) {lam : ℝ}
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hsb : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (liftVec A R w j : ℂ)) ∂sample ν n) -
        ∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (gaussVec ν A R x j : ℂ))
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) * Real.exp (-(2 * π ^ 2 * lam * ‖ξ‖ ^ 2)) *
        (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) := by
  rw [lift_transform_eq, gaussVec_transform_d weights hB d A R, ← edgeworth_vector_d weights hB d]
  refine (transform_comparison_d weights hB d hθ A R _ b hb hsb).trans ?_
  have e : ∀ j, (a j : ℂ) - 2 * π * ξ j * I = (a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I :=
    fun j => by push_cast; ring
  simp_rw [e]
  rw [norm_gauss_part weights hB]
  have err0 : 0 ≤ Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1) := errd_nonneg hθ b
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) err0
  have h := hqf (fun j => -(2 * π * ξ j))
  have hs : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]; congr 1; funext j; ring
  rw [hs] at h
  linarith

/-- **Three-band bound with the Gaussian low band.** -/
theorem lift_edge_L1_sharp_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {k n : ℕ}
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
        ‖∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (gaussVec ν A R x j : ℂ))
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
        Real.exp (qf (liftCov ν A R) a / 2) * F ξ) :
    ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (liftVec A R w j : ℂ)) ∂sample ν n) -
          ∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) *
            (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
          ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))) := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : (0 : ℝ) < 2 * π ^ 2 * lam := by positivity
  set E := Real.exp (qf (liftCov ν A R) a / 2)
  set err := Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  set Gl : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * lam * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have hGl : Integrable Gl := gauss_euclid_integrable hl'
  have herr : 0 ≤ err := errd_nonneg hθ b
  have hint := transform_diff_L1 (sample ν n)
    (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => (1 : ℝ)) measurable_const (liftVec A R) (liftVec_measurable A R)
    (edgeρd ν d) (edgeρd_measurable ν d) (gaussVec ν A R) (gaussVec_measurable ν A R) hv a
    (by simpa using liftVec_exp_integrable weights A R a) (edge_exp_integrable_d d A R a)
  refine (band_integral_split (Metric.closedBall 0 r) measurableSet_closedBall _
    (fun ξ => E * err * Gl ξ) (fun ξ => E * (F ξ * G ξ)) hint
    (hGl.const_mul _).integrableOn (hF.const_mul E) (fun ξ hξ => ?_) (fun ξ hξ => ?_)).trans ?_
  · have h1 := low_band_decay_d weights hB hd hθ A R a ξ b hb hqf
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

/-- The sharp band error. -/
def bandError2_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (v : ℝ≥0) (r g lam M β₀ β₁ : ℝ) (b : Fin n → ℝ) : ℝ :=
  (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (tiltExcess ν B A R a *
      Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
        Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (g * u₁ ^ 2 / M))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

/-- **Frequency integral with the sharp bands.** -/
theorem lift_edge_L1_plateau_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hαT : ∀ i, |∑ j, a j * A j i| ≤ T) (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1)
    {r g lam M β₀ β₁ : ℝ} (hr : 0 ≤ r) (hg : 0 < c * g) (hlam : 0 < lam) (hM : 0 < M)
    (h0 : 0 ≤ β₀) (h1 : 0 ≤ β₁)
    (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4) (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1)
    (hsb : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hgram : ∀ ξ : EuclideanSpace ℝ (Fin k),
      g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2)
    (hrow : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ M * ‖ξ‖ ^ 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (liftVec A R w j : ℂ)) ∂sample ν n) -
          ∫ x, (edgeρd ν d x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        bandError2_d ν d θ B c u₁ A R a v r g lam M β₀ β₁ b := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : 0 < π ^ 2 * lam := by positivity
  set Km := tiltExcess ν B A R a *
    Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))
  set Ke := Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d
  set P := g * u₁ ^ 2 / M
  have hKm : 0 ≤ Km := by unfold Km tiltExcess; positivity
  have hKe : 0 ≤ Ke := by unfold Ke; positivity
  set G : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ => Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
  set F : EuclideanSpace ℝ (Fin k) → ℝ := fun ξ =>
    Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Km * Real.exp (-(c * P)) +
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))
  have hGi : Integrable G := gauss_euclid_integrable hv'
  have midG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hg).const_mul Km).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have plG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) => Km * Real.exp (-(c * P)) * G ξ) :=
    hGi.const_mul _
  have edgG : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ) :=
    ((gauss_euclid_integrable hl').const_mul Ke).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (gauss_le_one ξ))
  have FG : ∀ ξ, F ξ * G ξ = Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ +
      Km * Real.exp (-(c * P)) * G ξ + Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ :=
    fun ξ => by simp only [F]; ring
  have FGi : Integrable (fun ξ => F ξ * G ξ) := by
    simp_rw [FG]; exact (midG.add plG).add edgG
  refine (lift_edge_L1_sharp_d weights hB hd hθ A R a hv hlam hqf b hb hsmall hsb F FGi.integrableOn
    (fun ξ _ => ?_)).trans ?_
  · have hE := edge_envelope_d weights hB hd A R a hlam h0 h1 hqf ξ (hlin ξ)
    have hT1 := lift_plateau_envelope weights hB hc hdamp A R a hαT hα hM ξ (hgram ξ) (hrow ξ)
    calc _ ≤ Real.exp (qf (liftCov ν A R) a / 2) * (Km * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) +
            Real.exp (-(c * P)))) +
          Real.exp (qf (liftCov ν A R) a / 2) * (Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) :=
          add_le_add hT1 hE
      _ = _ := by simp only [F]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold bandError2_d
    rw [add_assoc]
    refine add_le_add_left (?_ : _ ≤ _) _
    change _ ≤ Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
      Ke * (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))
    have e : ∫ ξ in (Metric.closedBall 0 r)ᶜ, F ξ * G ξ =
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ) +
        (∫ ξ in (Metric.closedBall 0 r)ᶜ, Km * Real.exp (-(c * P)) * G ξ) +
        ∫ ξ in (Metric.closedBall 0 r)ᶜ, Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ := by
      simp_rw [FG]
      have hab : IntegrableOn (fun ξ => Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ +
          Km * Real.exp (-(c * P)) * G ξ) (Metric.closedBall 0 r)ᶜ := (midG.add plG).integrableOn
      rw [integral_add hab edgG.integrableOn, integral_add midG.integrableOn plG.integrableOn]
    rw [e]
    have b1 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Km * Real.exp (-(c * g * ‖ξ‖ ^ 2)) * G ξ ≤
        Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) :=
      tail_mul_smoothing (k := k) (v := v) hg hKm hr
    have b3 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2)) * G ξ ≤
        Ke * (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)) :=
      tail_mul_smoothing (k := k) (v := v) hl' hKe hr
    have b2 : ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)ᶜ,
        Km * Real.exp (-(c * P)) * G ξ ≤
        Km * (Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) := by
      refine (setIntegral_le_integral plG (ae_of_all _ fun ξ => by positivity)).trans (le_of_eq ?_)
      rw [integral_const_mul, gauss_euclid_integral hv']; ring
    have : Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) +
        Km * (Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) =
        Km * (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
          Real.exp (-(c * P)) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) := by ring
    linarith

/-- The sharp band hypotheses at one tilt `a`, with error at most `ε`. -/
def BandHyp2_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B T c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) : Prop :=
  (∀ i, |∑ j, a j * A j i| ≤ T) ∧ (∀ i, |∑ j, a j * A j i| * B ≤ 1) ∧
  ∃ (r g lam M β₀ β₁ : ℝ) (b : Fin n → ℝ), 0 ≤ r ∧ 0 < c * g ∧ 0 < lam ∧ 0 < M ∧
    0 ≤ β₀ ∧ 0 ≤ β₁ ∧ (∀ i, b i ≤ 1 / 4) ∧ (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1 ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖) ∧
    (∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ M * ‖ξ‖ ^ 2) ∧
    bandError2_d ν d θ B c u₁ A R a v r g lam M β₀ β₁ b ≤ ε

open SelfNormalized.GaussianOrthant in
/-- **Smoothed orthant comparison with the sharp bands.** -/
theorem lift_edge_orthant2_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hband : ∀ a : Fin k → ℝ,
      (∑ i, (a i) ^ 2) ≤ 2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      BandHyp2_d ν d θ B T c u₁ A R v ε a) :
    |(∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y) -
        (∫ y in orthant t, smDens (Measure.pi fun _ : Fin n =>
          (gaussianReal 0 1).prod (gaussianReal 0 1)) (edgeρd ν d) (gaussVec ν A R) v y)| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
        gaussianOrthantMass H t := by
  have h₁ : ∀ a : Fin k → ℝ, Integrable (fun w => |(fun _ => (1 : ℝ)) w| *
      ∏ j, Real.exp (a j * liftVec A R w j)) (sample ν n) := fun a => by
    simpa using liftVec_exp_integrable weights A R a
  refine smoothed_orthant_of_L1 (sample ν n) _ (fun _ => (1 : ℝ)) measurable_const
    (integrable_const _) (liftVec A R) (liftVec_measurable A R) (edgeρd ν d) (edgeρd_measurable ν d)
    (edgeρd_integrable d) (gaussVec ν A R) (gaussVec_measurable ν A R) hv Rm H rs hs hinv hcH hBH hKR
    hκR hlo hhi hr hrlo t h ε ht hε (qf (liftCov ν A R)) hRQ (fun a _ => h₁ a)
    (fun a _ => edge_exp_integrable_d d A R a)
    (fun a _ => transform_diff_L1 _ _ _ measurable_const _ (liftVec_measurable A R) _
      (edgeρd_measurable ν d) _ (gaussVec_measurable ν A R) hv a (h₁ a) (edge_exp_integrable_d d A R a))
    (fun a ha => ?_)
  obtain ⟨hαT, hα, r, g, lam, M, β₀, β₁, b, hr0, hg, hlam, hM, h0, h1, hb, hsmall, hsb, hlin,
    hqf, hgram, hrow, hε'⟩ := hband a ha
  refine (lift_edge_L1_plateau_d weights hB hd hθ hc hdamp A R a hv hαT hα hr0 hg hlam hM h0 h1 b hb
    hsmall hsb hlin hqf hgram hrow).trans ?_
  exact mul_le_mul_of_nonneg_left hε' (Real.exp_pos _).le

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2, one intersection, noise removed, sharp bands.** -/
theorem lift_edge_unsmoothed2_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h ε : ℝ) (ht : ∀ i, |t i| ≤ h) (hε : 0 ≤ ε)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hband : ∀ a : Fin k → ℝ,
      (∑ i, (a i) ^ 2) ≤ 2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      BandHyp2_d ν d θ B T c u₁ A R v ε a)
    (hC : ∀ j, 0 < liftCov ν A R j j) {δs : ℝ} (hδs : 0 < δs) :
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ δs}) +
          k * (v / δs ^ 2)) +
        Real.sqrt (∫ x, edgeρd ν d x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / δs ^ 2)) := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  have hsm := lift_edge_orthant2_d weights hB hd hθ hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR
    hlo hhi hr hrlo t h ε ht hε hRQ hband
  have n1 := noise_removal (sample ν n) (fun _ => (1 : ℝ)) measurable_const (memLp_const 1)
    (liftVec A R) (liftVec_measurable A R) hv t hδs
  have n2 := noise_removal P₂ (edgeρd ν d) (edgeρd_measurable ν d) (edgeρd_memLp d) (gaussVec ν A R)
    (gaussVec_measurable ν A R) hv t hδs
  have e1 : ∫ _ in liftVec A R ⁻¹' orthant t, (1 : ℝ) ∂sample ν n =
      (sample ν n).real (liftVec A R ⁻¹' orthant t) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [e1] at n1
  simp only [one_pow, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Real.sqrt_one, one_mul] at n1
  have strip2 : ∑ j, P₂.real {x | |gaussVec ν A R x j - t j| ≤ δs} ≤
      ∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j) :=
    Finset.sum_le_sum fun j _ => gaussVec_strip weights hB A R j (hC j) (t j) hδs.le
  have n2' := n2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.sqrt_le_sqrt strip2) _) (Real.sqrt_nonneg _))
  set a := (sample ν n).real (liftVec A R ⁻¹' orthant t)
  set a' := ∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y
  set b' := ∫ y in orthant t, smDens P₂ (edgeρd ν d) (gaussVec ν A R) v y
  set b := ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x ∂P₂
  calc |a - b| = |(a - a') + (a' - b') + (b' - b)| := by ring_nf
    _ ≤ |a - a'| + |a' - b'| + |b' - b| := abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_sub_comm b' b]
        linarith


/-- **Per-row sharp band hypotheses.** The low-band weights are the row sizes
`bᵢ = (s + 2πr)(ρ_{A,i}B + ρ_{R,i}(B²+1))`, so `Σ bᵢ⁴` is governed by the fourth moments of the
coefficient rows instead of their maxima. -/
theorem bandHyp2_of_rows_d (hB : 0 ≤ B) {T c u₁ : ℝ} {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) {s ρA ρR gA lam r : ℝ} (ρAi ρRi : Fin n → ℝ)
    (hs : 0 ≤ s) (hρA : 0 < ρA) (hρR : 0 ≤ ρR) (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i)
    (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hT : s * ρA ≤ T) (hsB : s * ρA * B ≤ 1)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (4 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (hr : 0 ≤ r)
    (hb : ∀ i, (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)) ≤ 1 / 4)
    (hsmall : (∑ i, ((s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 3) / 6 +
      ∑ i, ((s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ^ 4 ≤ 1)
    (herr : bandError2_d ν d θ B c u₁ A R a v r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
      (s * ρA * B + s * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1)))
      (fun i => (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ≤ ε) :
    BandHyp2_d ν d θ B T c u₁ A R v ε a := by
  set β₀ := s * ρA * B + s * ρR * (B ^ 2 + 1)
  set β₁ := 2 * π * (ρA * B + ρR * (B ^ 2 + 1))
  have hα : ∀ i, |∑ j, a j * A j i| ≤ s * ρA := fun i => abs_sum_mul_le_vec a _ hs hρA.le ha (hA i)
  have hγ : ∀ i, |∑ j, a j * R j i| ≤ s * ρR := fun i => abs_sum_mul_le_vec a _ hs hρR ha (hR i)
  have hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖ := by
    intro ξ i
    have e1 := (norm_zsum_le a ξ _ hρA.le (hA i)).trans (add_le_add_right (hα i) _)
    have e2 := (norm_zsum_le a ξ _ hρR (hR i)).trans (add_le_add_right (hγ i) _)
    have := add_le_add (mul_le_mul_of_nonneg_right e1 hB)
      (mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1))
    refine this.trans (le_of_eq ?_)
    simp only [β₀, β₁]; ring
  have hrow_b : ∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤
      (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)) := by
    intro ξ hξ i
    have hαi := abs_sum_mul_le_vec a _ hs (hρAi i) ha (hAi i)
    have hγi := abs_sum_mul_le_vec a _ hs (hρRi i) ha (hRi i)
    have e1 := (norm_zsum_le a ξ _ (hρAi i) (hAi i)).trans (add_le_add hαi
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (hρAi i)) (by positivity)))
    have e2 := (norm_zsum_le a ξ _ (hρRi i) (hRi i)).trans (add_le_add hγi
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (hρRi i)) (by positivity)))
    have := add_le_add (mul_le_mul_of_nonneg_right e1 hB)
      (mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1))
    refine this.trans (le_of_eq ?_)
    ring
  have h0 : 0 ≤ β₀ := by positivity
  have h1 : 0 ≤ β₁ := by positivity
  refine ⟨fun i => (hα i).trans hT, fun i => (mul_le_mul_of_nonneg_right (hα i) hB).trans hsB,
    r, 4 * π ^ 2 * gA, lam, 4 * π ^ 2 * ρA ^ 2, β₀, β₁,
    fun i => (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1)), hr, hcg, hlam,
    by positivity, h0, h1, hb, hsmall, hrow_b, hlin, hqf, fun ξ => ?_, fun ξ i => ?_, herr⟩
  · have hx := hgA (fun j => -(2 * π * ξ j))
    have hs' : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      rw [euclid_norm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs'] at hx
    linarith
  · have e : ∑ j, (-(2 * π * ξ j)) * A j i = -(2 * π) * ∑ j, ξ j * A j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, mul_pow, neg_sq]
    have h := abs_sum_mul_le ξ _ hρA.le (hA i)
    have h2 : (∑ j, ξ j * A j i) ^ 2 ≤ (‖ξ‖ * ρA) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc (2 * π) ^ 2 * (∑ j, ξ j * A j i) ^ 2 ≤ (2 * π) ^ 2 * (‖ξ‖ * ρA) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * π ^ 2 * ρA ^ 2 * ‖ξ‖ ^ 2 := by ring

/-- The uniform-in-tilt sharp band error (tilt radius `s`, per-row sizes `ρ_{A,i}`, `ρ_{R,i}`). -/
def bandErrorU_d (ν : ProbabilityMeasure ℝ) (d : ℕ) (θ : ℝ) (B c u₁ : ℝ) {k n : ℕ} (v : ℝ≥0) (s r g lam M β₀ β₁ : ℝ)
    (ρAi ρRi b : Fin n → ℝ) : ℝ :=
  (Real.exp (∑ i, b i ^ 3 / 6) * (Real.exp (∑ i, ((b i ^ 3 / 6 + b i ^ 4) ^ 2 + b i ^ 4)) - 1) + Real.exp (θ * ∑ i, b i ^ 3 / 6) / θ ^ (d + 1)) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (Real.exp (∑ i, (s * ρAi i * (s * ρRi i) * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
        2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) *
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (g * u₁ ^ 2 / M))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (Real.exp 1 * (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam / d)))) ^ d) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

theorem bandError2_le_U_d {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (v : ℝ≥0)
    {c u₁ s r g lam M β₀ β₁ : ℝ} (ρAi ρRi b : Fin n → ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i) (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hcg : 0 ≤ c * g) :
    bandError2_d ν d θ B c u₁ A R a v r g lam M β₀ β₁ b ≤
      bandErrorU_d ν d θ B c u₁ (k := k) v s r g lam M β₀ β₁ ρAi ρRi b := by
  unfold bandError2_d bandErrorU_d
  have hα : ∀ i, |∑ j, a j * A j i| ≤ s * ρAi i := fun i => abs_sum_mul_le_vec a _ hs (hρAi i) ha (hAi i)
  have hγ : ∀ i, |∑ j, a j * R j i| ≤ s * ρRi i := fun i => abs_sum_mul_le_vec a _ hs (hρRi i) ha (hRi i)
  have hTE : tiltExcess ν B A R a ≤ Real.exp (∑ i, (s * ρAi i * (s * ρRi i) *
      |∫ w, w ^ 3 ∂(ν : Measure ℝ)| + 2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) := by
    unfold tiltExcess
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ => add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (hα i) (hγ i) (abs_nonneg _) (by
        have := hρAi i; positivity)) (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hα i) 3) (by norm_num)) (by positivity)
  have hE : Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
      Real.exp (c * u₁ ^ 2)) ≤
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
      (Real.exp_pos _).le)
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hγ i) (by positivity : (0:ℝ) ≤ B ^ 2 + 1))
    linarith
  have hK : 0 ≤ Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
      Real.exp (-(c * (g * u₁ ^ 2 / M))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) := by
    have h1 : 0 ≤ (π / (c * g / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by linarith)) _
    have h2 : 0 ≤ (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul hTE hE (Real.exp_pos _).le (Real.exp_pos _).le) hK
  linarith

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2 for one intersection from the row data** (the conditional Edgeworth lift with
an explicit error): tilt radius `S² = 2((B_H/κ_R) k h² + k)`. -/
theorem lift_rows_bound_d (weights : weightClass ν B) (hB : 0 ≤ B) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 ≤ θ) {T c u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) {v : ℝ≥0} (hv : v ≠ 0)
    (Rm H : Matrix (Fin k) (Fin k) ℝ) (rs : ∀ i j, Rm i j = Rm j i) (hs : ∀ i j, H i j = H j i)
    (hinv : H * Rm = 1) {cH BH KR κR : ℝ} (hcH : 0 < cH) (hBH : 0 ≤ BH) (hKR : 0 ≤ KR)
    (hκR : 0 < κR)
    (hlo : ∀ z, cH * (∑ i, (z i) ^ 2) ≤ bil H z z) (hhi : ∀ z, bil H z z ≤ BH * (∑ i, (z i) ^ 2))
    (hr : ∀ z, bil Rm z z ≤ KR * (∑ i, (z i) ^ 2))
    (hrlo : ∀ z, κR * (∑ i, (z i) ^ 2) ≤ bil Rm z z)
    (t : Vec k) (h : ℝ) (ht : ∀ i, |t i| ≤ h)
    (hRQ : ∀ a, bil Rm a a = qf (liftCov ν A R) a + v * ∑ j, a j ^ 2)
    (hC : ∀ j, 0 < liftCov ν A R j j) {δs : ℝ} (hδs : 0 < δs)
    {ρA ρR gA lam r : ℝ} (ρAi ρRi : Fin n → ℝ)
    (hρA : 0 < ρA) (hρR : 0 ≤ ρR) (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (4 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (hr0 : 0 ≤ r) :
    let S := Real.sqrt (2 * ((BH / κR) * ((k : ℝ) * h ^ 2) + (k : ℝ)))
    let b := fun i => (S + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))
    S * ρA ≤ T → S * ρA * B ≤ 1 → (∀ i, b i ≤ 1 / 4) →
    (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1 →
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      bandErrorU_d ν d θ B c u₁ (k := k) v S r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
          (S * ρA * B + S * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1))) ρAi ρRi b *
          (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ δs}) +
          k * (v / δs ^ 2)) +
        Real.sqrt (∫ x, edgeρd ν d x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * δs / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / δs ^ 2)) := by
  intro S b hT hsB hb hsmall
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hε : 0 ≤ bandErrorU_d ν d θ B c u₁ (k := k) v S r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
      (S * ρA * B + S * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1))) ρAi ρRi b := by
    have hb0 : ∀ i, 0 ≤ b i := fun i => by
      have := hρAi i; have := hρRi i; simp only [b]; positivity
    have h4 : 0 ≤ ∑ i, b i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ ∑ i, b i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hb0 i) 3
    have p1 : 0 ≤ (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have p2 : 0 ≤ (π / (c * (4 * π ^ 2 * gA) / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by linarith)) _
    have p3 : 0 ≤ (π / (2 * π ^ 2 * (v : ℝ))) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have p4 : 0 ≤ (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg Real.pi_pos.le (by positivity)) _
    have e0 := errd_nonneg (d := d) hθ b
    unfold bandErrorU_d
    refine add_nonneg (add_nonneg (mul_nonneg e0 p1) (by positivity)) (by positivity)
  refine lift_edge_unsmoothed2_d weights hB hd hθ hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR hlo hhi
    hr hrlo t h _ ht hε hRQ (fun a ha => ?_) hC hδs
  have ha' : ∑ j, a j ^ 2 ≤ S ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact ha
  exact bandHyp2_of_rows_d hB A R v _ a ρAi ρRi hS0 hρA hρR hρAi hρRi ha' hA hR hAi hRi hT hsB hgA
    hcg hlam hqf hr0 hb hsmall
    (bandError2_le_U_d A R a v ρAi ρRi b hB hS0 hρAi hρRi ha' hAi hRi hcg.le)

end Section811
end OrdinaryWildThreeHalves
