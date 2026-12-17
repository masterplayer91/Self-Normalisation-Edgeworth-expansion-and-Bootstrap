/-
  §8.11, Lemma 8.11.2 for one intersection with the sharp bands.
  * `bandError2`: low band `err(b)(π/(2π²λ))^{k/2}` (no smoothing factor), Gram-damped band
    with Gaussian tail beyond `r`, the plateau `e^{-c g u₁²/M}(π/(2π²v))^{k/2}` (the only place the
    smoothing variance enters, multiplied by an exponentially small factor), Edgeworth tail;
  * `lift_edge_L1_plateau`, `BandHyp2`, `lift_edge_orthant2`, `lift_edge_unsmoothed2`.
-/
import SelfNormalized.Section811SharpBand
import SelfNormalized.Section811Plateau
import SelfNormalized.Section811Unsmoothed

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The sharp band error. -/
def bandError2 (ν : ProbabilityMeasure ℝ) (B c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (v : ℝ≥0) (r g lam M β₀ β₁ : ℝ) (b : Fin n → ℝ) : ℝ :=
  (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (tiltExcess ν B A R a *
      Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
        Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (g * u₁ ^ 2 / M))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

/-- **Frequency integral with the sharp bands.** -/
theorem lift_edge_L1_plateau (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ}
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
          ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
            (gaussVec ν A R x j : ℂ))
            ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        bandError2 ν B c u₁ A R a v r g lam M β₀ β₁ b := by
  have hv' : (0 : ℝ) < 2 * π ^ 2 * v := by
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.mp h.symm))
    positivity
  have hl' : 0 < π ^ 2 * lam := by positivity
  set Km := tiltExcess ν B A R a *
    Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))
  set Ke := 1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))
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
  refine (lift_edge_L1_sharp weights hB A R a hv hlam hqf b hb hsmall hsb F FGi.integrableOn
    (fun ξ _ => ?_)).trans ?_
  · have hE := edge_envelope weights hB A R a hlam h0 h1 hqf ξ (hlin ξ)
    have hT1 := lift_plateau_envelope weights hB hc hdamp A R a hαT hα hM ξ (hgram ξ) (hrow ξ)
    calc _ ≤ Real.exp (qf (liftCov ν A R) a / 2) * (Km * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) +
            Real.exp (-(c * P)))) +
          Real.exp (qf (liftCov ν A R) a / 2) * (Ke * Real.exp (-(π ^ 2 * lam * ‖ξ‖ ^ 2))) :=
          add_le_add hT1 hE
      _ = _ := by simp only [F]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold bandError2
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
def BandHyp2 (ν : ProbabilityMeasure ℝ) (B T c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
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
    bandError2 ν B c u₁ A R a v r g lam M β₀ β₁ b ≤ ε

open SelfNormalized.GaussianOrthant in
/-- **Smoothed orthant comparison with the sharp bands.** -/
theorem lift_edge_orthant2 (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ}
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
      BandHyp2 ν B T c u₁ A R v ε a) :
    |(∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y) -
        (∫ y in orthant t, smDens (Measure.pi fun _ : Fin n =>
          (gaussianReal 0 1).prod (gaussianReal 0 1)) (edgeρ ν) (gaussVec ν A R) v y)| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
        gaussianOrthantMass H t := by
  have h₁ : ∀ a : Fin k → ℝ, Integrable (fun w => |(fun _ => (1 : ℝ)) w| *
      ∏ j, Real.exp (a j * liftVec A R w j)) (sample ν n) := fun a => by
    simpa using liftVec_exp_integrable weights A R a
  refine smoothed_orthant_of_L1 (sample ν n) _ (fun _ => (1 : ℝ)) measurable_const
    (integrable_const _) (liftVec A R) (liftVec_measurable A R) (edgeρ ν) (edgeρ_measurable ν)
    edgeρ_integrable (gaussVec ν A R) (gaussVec_measurable ν A R) hv Rm H rs hs hinv hcH hBH hKR
    hκR hlo hhi hr hrlo t h ε ht hε (qf (liftCov ν A R)) hRQ (fun a _ => h₁ a)
    (fun a _ => edge_exp_integrable A R a)
    (fun a _ => transform_diff_L1 _ _ _ measurable_const _ (liftVec_measurable A R) _
      (edgeρ_measurable ν) _ (gaussVec_measurable ν A R) hv a (h₁ a) (edge_exp_integrable A R a))
    (fun a ha => ?_)
  obtain ⟨hαT, hα, r, g, lam, M, β₀, β₁, b, hr0, hg, hlam, hM, h0, h1, hb, hsmall, hsb, hlin,
    hqf, hgram, hrow, hε'⟩ := hband a ha
  refine (lift_edge_L1_plateau weights hB hc hdamp A R a hv hαT hα hr0 hg hlam hM h0 h1 b hb
    hsmall hsb hlin hqf hgram hrow).trans ?_
  exact mul_le_mul_of_nonneg_left hε' (Real.exp_pos _).le

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2, one intersection, noise removed, sharp bands.** -/
theorem lift_edge_unsmoothed2 (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ}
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
      BandHyp2 ν B T c u₁ A R v ε a)
    (hC : ∀ j, 0 < liftCov ν A R j j) {d : ℝ} (hd : 0 < d) :
    |(sample ν n).real (liftVec A R ⁻¹' orthant t) -
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      ε * (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ d}) +
          k * (v / d ^ 2)) +
        Real.sqrt (∫ x, edgeρ ν x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * d / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / d ^ 2)) := by
  set P₂ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure P₂ := Measure.pi.instIsProbabilityMeasure _
  have hsm := lift_edge_orthant2 weights hB hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR
    hlo hhi hr hrlo t h ε ht hε hRQ hband
  have n1 := noise_removal (sample ν n) (fun _ => (1 : ℝ)) measurable_const (memLp_const 1)
    (liftVec A R) (liftVec_measurable A R) hv t hd
  have n2 := noise_removal P₂ (edgeρ ν) (edgeρ_measurable ν) edgeρ_memLp (gaussVec ν A R)
    (gaussVec_measurable ν A R) hv t hd
  have e1 : ∫ _ in liftVec A R ⁻¹' orthant t, (1 : ℝ) ∂sample ν n =
      (sample ν n).real (liftVec A R ⁻¹' orthant t) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [e1] at n1
  simp only [one_pow, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one,
    Real.sqrt_one, one_mul] at n1
  have strip2 : ∑ j, P₂.real {x | |gaussVec ν A R x j - t j| ≤ d} ≤
      ∑ j, 2 * d / Real.sqrt (2 * π * liftCov ν A R j j) :=
    Finset.sum_le_sum fun j _ => gaussVec_strip weights hB A R j (hC j) (t j) hd.le
  have n2' := n2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.sqrt_le_sqrt strip2) _) (Real.sqrt_nonneg _))
  set a := (sample ν n).real (liftVec A R ⁻¹' orthant t)
  set a' := ∫ y in orthant t, smDens (sample ν n) (fun _ => (1 : ℝ)) (liftVec A R) v y
  set b' := ∫ y in orthant t, smDens P₂ (edgeρ ν) (gaussVec ν A R) v y
  set b := ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x ∂P₂
  calc |a - b| = |(a - a') + (a' - b') + (b' - b)| := by ring_nf
    _ ≤ |a - a'| + |a' - b'| + |b' - b| := abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_sub_comm b' b]
        linarith


end Section811
end OrdinaryWildThreeHalves
