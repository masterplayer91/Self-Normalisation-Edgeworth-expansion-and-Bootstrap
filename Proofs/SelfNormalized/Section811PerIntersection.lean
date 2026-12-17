/-
  §8.11, Lemma 8.11.2 for one intersection: the smoothed orthant comparison of the lifted vector
  with its Edgeworth measure, with every transform hypothesis discharged.
  * `bandError`: the explicit frequency error `ε(a)` of `lift_edge_L1_explicit`;
  * `BandHyp`: the band parameters `r, r₂, g, λ, β₀, β₁, b` with their conditions at a tilt `a`;
  * `lift_edge_orthant`: if `BandHyp` holds with `ε(a) ≤ ε` at every admissible tilt, then
    `|∫_O f_lift - ∫_O f_edge| ≤ ε Cᵏ G_H(O)` for the smoothed densities.
-/
import SelfNormalized.Section811BandIntegral

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The explicit band error. -/
def bandError (ν : ProbabilityMeasure ℝ) (B c u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (a : Fin k → ℝ) (v : ℝ≥0) (r r₂ g lam β₀ β₁ : ℝ) (b : Fin n → ℝ) : ℝ :=
  (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) *
      (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2) +
    ((tiltExcess ν B A R a *
      Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
        Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2)) +
    (tiltExcess ν B A R a * Real.exp ((∑ i, |∑ j, a j * R j i|) * (B ^ 2 + 1))) *
      (Real.exp (-(2 * π ^ 2 * v * r₂ ^ 2 / 2)) * (π / (2 * π ^ 2 * v / 2)) ^ ((k : ℝ) / 2)) +
    (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2)))

/-- The band hypotheses at one tilt `a`, with error at most `ε`. -/
def BandHyp (ν : ProbabilityMeasure ℝ) (B T c v₀ u₁ : ℝ) {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) : Prop :=
  (∀ i, |∑ j, a j * A j i| ≤ T) ∧ (∀ i, |∑ j, a j * A j i| * B ≤ 1) ∧
  ∃ (r r₂ g lam β₀ β₁ : ℝ) (b : Fin n → ℝ), 0 ≤ r ∧ 0 ≤ r₂ ∧ 0 < c * g ∧ 0 < lam ∧
    0 ≤ β₀ ∧ 0 ≤ β₁ ∧ (∀ i, b i ≤ 1 / 4) ∧ (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1 ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r → ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖) ∧
    (∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r₂ → ∀ i, |∑ j, (-(2 * π * ξ j)) * R j i| ≤ v₀) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), ‖ξ‖ ≤ r₂ → ∀ i,
      (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ u₁ ^ 2) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin k), g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) ∧
    bandError ν B c u₁ A R a v r r₂ g lam β₀ β₁ b ≤ ε

theorem edgeρ_integrable {n : ℕ} :
    Integrable (edgeρ ν) (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := edge_exp_integrable (ν := ν) (k := 0) (n := n) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  exact h.mono' (edgeρ_measurable ν).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs])

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2, one intersection.** -/
theorem lift_edge_orthant (weights : weightClass ν B) (hB : 0 ≤ B) {T c v₀ u₁ : ℝ}
    (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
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
      BandHyp ν B T c v₀ u₁ A R v ε a) :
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
  obtain ⟨hαT, hα, r, r₂, g, lam, β₀, β₁, b, hr0, hr₂, hg, hlam, h0, h1, hb, hsmall, hsb, hlin,
    hqf, hδ, hβ, hgram, hε'⟩ := hband a ha
  refine (lift_edge_L1_explicit weights hB hc hdamp A R a hv hαT hα hr0 hr₂ hg hlam h0 h1 b hb
    hsmall hsb hlin hqf hδ hβ hgram).trans ?_
  exact mul_le_mul_of_nonneg_left hε' (Real.exp_pos _).le

end Section811
end OrdinaryWildThreeHalves
