/-
  §8.11, Lemma 8.11.2 for one intersection, without smoothing noise:
  `|P(Y ∈ O) - ∫_{Y^G ∈ O} (1 + Σ qᵢ)| ≤ ε Cᵏ G_H(O) + noise_sample + noise_edge`, where
  `noise_sample = √(Σⱼ P(|Y_j - t_j| ≤ d)) + k v/d²` and
  `noise_edge = ‖1 + Σqᵢ‖₂ (√(Σⱼ 2d/√(2πC_jj)) + k v/d²)` (`lift_edge_unsmoothed`), and the sample
  strip sum through the Gaussian-kernel concentration under (M1) (`sample_strip_sum`).
-/
import SelfNormalized.Section811EdgeNoise

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

open SelfNormalized.GaussianOrthant in
/-- **Lemma 8.11.2, one intersection, noise removed.** -/
theorem lift_edge_unsmoothed (weights : weightClass ν B) (hB : 0 ≤ B) {T c v₀ u₁ : ℝ}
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
      BandHyp ν B T c v₀ u₁ A R v ε a)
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
  have hsm := lift_edge_orthant weights hB hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR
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

/-- The sample strip sum under (M1), coordinate by coordinate from `lift_concentration`. -/
theorem sample_strip_sum (weights : weightClass ν B) {k n : ℕ} (A R : Fin k → Vec n)
    {c v₀ u₁ ρ ε₀ Ξ : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hS : ∀ j, 0 < ∑ i, A j i ^ 2)
    (hdamp : ∀ u v : ℝ, |v| ≤ v₀ → ‖quadCF ν 0 u v‖ ≤ Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM1 : ∀ u v : ℝ, ε₀ ≤ |u| + |v| → ‖quadCF ν 0 u v‖ ≤ ρ)
    (hr : ∀ j i, Ξ * |R j i| ≤ v₀) (ha : ∀ j i, Ξ ^ 2 * A j i ^ 2 ≤ u₁ ^ 2)
    (Is : Fin k → Finset (Fin n)) (hI : ∀ j, ∀ i ∈ Is j, ε₀ ≤ Ξ * |A j i|) {d : ℝ} (hd : 0 < d)
    (t : Fin k → ℝ) :
    ∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ d} ≤
      ∑ j, Real.exp (1 / 2) * (d / Real.sqrt (2 * (c * ∑ i, A j i ^ 2)) + ρ ^ (Is j).card) :=
  Finset.sum_le_sum fun j _ =>
    lift_concentration ν weights (A j) (R j) hc hρ0 (hS j) hdamp hM1 (hr j) (ha j) (Is j)
      (hI j) hd (t j)

end Section811
end OrdinaryWildThreeHalves
