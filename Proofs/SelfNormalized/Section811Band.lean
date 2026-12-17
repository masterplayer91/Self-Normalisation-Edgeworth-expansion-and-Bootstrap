/-
  §8.11, Lemma 8.11.2: the band-split transform profile.
  * `smoothed_orthant_of_L1`: the smoothed orthant comparison with the profile
    `δ_a(ξ) = e^{-Q(a)/2} ‖T₁ - T₂‖`, so only `∫ ‖T₁ - T₂‖ e^{-2π²v|ξ|²} ≤ e^{Q(a)/2} ε` is needed;
  * `low_band_pointwise`: on the low band, `‖T_lift - T_edge‖ ≤ e^{qf(a)/2} · err(b)`;
  * `edge_transform_norm`: everywhere, `‖T_edge‖ ≤ e^{(qf a - qf 2πξ)/2} (1 + Σ bᵢ³/6)`;
  * `band_integral_split`: splitting the frequency integral over a set and its complement.
-/
import SelfNormalized.Section811Instance

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open SelfNormalized.GaussianOrthant in
/-- The smoothed orthant comparison from an `L¹` bound on the transform difference. -/
theorem smoothed_orthant_of_L1 {k : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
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
    (hint : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
        ‖(∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
          ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))))
    (hL1 : ∀ a : Fin k → ℝ, (∑ i, (a i) ^ 2) ≤ 2 * ((B / κ) * ((k : ℝ) * h ^ 2) + (k : ℝ)) →
      ∫ ξ : EuclideanSpace ℝ (Fin k),
        ‖(∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
          ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂‖ *
        Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) ≤ Real.exp (Q a / 2) * ε) :
    |(∫ y in orthant t, smDens P₁ ρ₁ X₁ v y) - (∫ y in orthant t, smDens P₂ ρ₂ X₂ v y)| ≤
      ε * (2 * Real.exp (K / 2) * Real.exp (1 + B / 2) * Real.sqrt (π / (c / 2))) ^ k *
        gaussianOrthantMass H t := by
  set D : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) → ℝ := fun a ξ =>
    ‖(∫ x, (ρ₁ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₁ x j) ∂P₁) -
      ∫ x, (ρ₂ x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * X₂ x j) ∂P₂‖ with hD
  refine smoothed_orthant_comparison P₁ P₂ ρ₁ hρ₁ hρ₁i X₁ hX₁ ρ₂ hρ₂ hρ₂i X₂ hX₂ hv R H rs hs
    hinv hc hB hK hκ hlo hhi hr hrlo t h ε ht hε Q hRQ h₁ h₂
    (fun a ξ => Real.exp (-(Q a / 2)) * D a ξ) (fun a _ ξ => ?_) (fun a ha => ?_)
    (fun a ha => ?_)
  · rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · exact ((hint a ha).const_mul (Real.exp (-(Q a / 2)))).congr
      (ae_of_all _ fun ξ => by simp only [hD]; ring)
  · have e : ∫ ξ, Real.exp (-(Q a / 2)) * D a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) =
        Real.exp (-(Q a / 2)) * ∫ ξ, D a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2)) := by
      rw [← integral_const_mul]; congr 1; funext ξ; ring
    rw [e]
    calc Real.exp (-(Q a / 2)) * ∫ ξ, D a ξ * Real.exp (-(2 * π ^ 2 * v * ‖ξ‖ ^ 2))
        ≤ Real.exp (-(Q a / 2)) * (Real.exp (Q a / 2) * ε) :=
          mul_le_mul_of_nonneg_left (hL1 a ha) (Real.exp_pos _).le
      _ = ε := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Splitting a frequency integral over a band and its complement. -/
theorem band_integral_split {α : Type*} [MeasurableSpace α] {μ : Measure α} (S : Set α)
    (hS : MeasurableSet S) (F f₁ f₂ : α → ℝ) (hF : Integrable F μ)
    (h₁ : IntegrableOn f₁ S μ) (h₂ : IntegrableOn f₂ Sᶜ μ)
    (hlow : ∀ ξ ∈ S, F ξ ≤ f₁ ξ) (hhigh : ∀ ξ ∈ Sᶜ, F ξ ≤ f₂ ξ) :
    ∫ ξ, F ξ ∂μ ≤ (∫ ξ in S, f₁ ξ ∂μ) + ∫ ξ in Sᶜ, f₂ ξ ∂μ := by
  rw [← integral_add_compl hS hF]
  exact add_le_add (setIntegral_mono_on hF.integrableOn h₁ hS hlow)
    (setIntegral_mono_on hF.integrableOn h₂ hS.compl hhigh)

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- The Edgeworth transform at `z = a - 2πiξ`, in closed form. -/
theorem edge_transform_eq (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a : Fin k → ℝ) (ξ : Fin k → ℝ) :
    ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∏ i, Complex.exp ((∫ w, liftRow B (∑ j, ((a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I) * A j i)
        (∑ j, ((a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I) * R j i) w ^ 2 ∂(ν : Measure ℝ)) / 2)) *
        (1 + ∑ i, (∫ w, liftRow B (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i)
          (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i) w ^ 3 ∂(ν : Measure ℝ)) / 6) := by
  rw [gaussVec_transform weights hB A R]
  have e : ∀ j, (a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I = (a j : ℂ) - 2 * π * ξ j * I :=
    fun j => by push_cast; ring
  simp_rw [e]

/-- **Edgeworth transform bound**, valid at every frequency. -/
theorem edge_transform_norm (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a ξ : Fin k → ℝ) (b : Fin n → ℝ)
    (hsb : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i) :
    ‖∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (gaussVec ν A R x j : ℂ))
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp ((qf (liftCov ν A R) a - qf (liftCov ν A R) (fun j => -(2 * π * ξ j))) / 2) *
        (1 + ∑ i, b i ^ 3 / 6) := by
  rw [edge_transform_eq weights hB, norm_mul, norm_gauss_part weights hB]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  refine add_le_add_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
  rw [norm_div, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_lift_third_le hB _ _ (hsb i)) (by norm_num)

/-- The sample transform of the lifted vector at `z = a - 2πiξ`. -/
theorem lift_transform_eq {k n : ℕ} (A R : Fin k → Vec n) (z : Fin k → ℂ) :
    ∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, z j * (liftVec A R w j : ℂ)) ∂sample ν n =
      ∫ w, Complex.exp (∑ j, z j * (liftSum (A j) (R j) w : ℂ)) ∂sample ν n := by
  simp [liftVec]

/-- **Low-band pointwise bound** for the lifted vector against the Edgeworth measure. -/
theorem low_band_pointwise (weights : weightClass ν B) (hB : 0 ≤ B) {k n : ℕ}
    (A R : Fin k → Vec n) (a ξ : Fin k → ℝ) (b : Fin n → ℝ) (hb : ∀ i, b i ≤ 1 / 4)
    (hsb : ∀ i, ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ b i)
    (hsmall : (∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4 ≤ 1) :
    ‖(∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (liftVec A R w j : ℂ)) ∂sample ν n) -
        ∫ x, (edgeρ ν x : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
          (gaussVec ν A R x j : ℂ))
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) := by
  rw [lift_transform_eq, gaussVec_transform weights hB A R, ← edgeworth_vector weights hB]
  refine (transform_comparison weights hB A R _ b hb hsb hsmall).trans ?_
  have e : ∀ j, (a j : ℂ) - 2 * π * ξ j * I = (a j : ℂ) + ((-(2 * π * ξ j) : ℝ) : ℂ) * I :=
    fun j => by push_cast; ring
  simp_rw [e]
  rw [norm_gauss_part weights hB]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have := liftCov_psd weights A R (fun j => -(2 * π * ξ j))
  linarith

end Section811
end OrdinaryWildThreeHalves
