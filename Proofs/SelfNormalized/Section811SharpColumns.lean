/-
  §8.11, the sharp band parameters from the column data.
  `bandHyp2_of_columns`: `BandHyp2` with `g = 4π²g_A`, row bound `M = 4π²ρ_A²`,
  `β₀ = sρ_A B + sρ_R(B²+1)`, `β₁ = 2π(ρ_A B + ρ_R(B²+1))`, `b = β₀ + β₁ r`.
-/
import SelfNormalized.Section811SharpLift
import SelfNormalized.Section811BandColumns

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem bandHyp2_of_columns (hB : 0 ≤ B) {T c u₁ : ℝ} {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) {s ρA ρR gA lam r : ℝ} (hs : 0 ≤ s) (hρA : 0 < ρA)
    (hρR : 0 ≤ ρR) (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hT : s * ρA ≤ T) (hsB : s * ρA * B ≤ 1)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (4 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x) (hr : 0 ≤ r)
    (hb : (s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r ≤ 1 / 4)
    (hsmall : (n * ((s * ρA * B + s * ρR * (B ^ 2 + 1)) +
        2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r) ^ 3) / 6 +
      n * ((s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r) ^ 4 ≤ 1)
    (herr : bandError2 ν B c u₁ A R a v r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
      (s * ρA * B + s * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1)))
      (fun _ => (s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r)
      ≤ ε) :
    BandHyp2 ν B T c u₁ A R v ε a := by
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
  have h0 : 0 ≤ β₀ := by positivity
  have h1 : 0 ≤ β₁ := by positivity
  refine ⟨fun i => (hα i).trans hT, fun i => (mul_le_mul_of_nonneg_right (hα i) hB).trans hsB,
    r, 4 * π ^ 2 * gA, lam, 4 * π ^ 2 * ρA ^ 2, β₀, β₁, fun _ => β₀ + β₁ * r, hr, hcg, hlam,
    by positivity, h0, h1, fun _ => hb, ?_, fun ξ hξ i => (hlin ξ i).trans ?_, hlin, hqf,
    fun ξ => ?_, fun ξ i => ?_, herr⟩
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsmall
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hξ h1) _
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

/-- **Per-row sharp band hypotheses.** The low-band weights are the row sizes
`bᵢ = (s + 2πr)(ρ_{A,i}B + ρ_{R,i}(B²+1))`, so `Σ bᵢ⁴` is governed by the fourth moments of the
coefficient rows instead of their maxima. -/
theorem bandHyp2_of_rows (hB : 0 ≤ B) {T c u₁ : ℝ} {k n : ℕ} (A R : Fin k → Vec n)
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
    (herr : bandError2 ν B c u₁ A R a v r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
      (s * ρA * B + s * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1)))
      (fun i => (s + 2 * π * r) * (ρAi i * B + ρRi i * (B ^ 2 + 1))) ≤ ε) :
    BandHyp2 ν B T c u₁ A R v ε a := by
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
def bandErrorU (ν : ProbabilityMeasure ℝ) (B c u₁ : ℝ) {k n : ℕ} (v : ℝ≥0) (s r g lam M β₀ β₁ : ℝ)
    (ρAi ρRi b : Fin n → ℝ) : ℝ :=
  (((∑ i, b i ^ 3) / 6 + ∑ i, b i ^ 4) ^ 2 + ∑ i, b i ^ 4) *
      (π / (2 * π ^ 2 * lam)) ^ ((k : ℝ) / 2) +
    (Real.exp (∑ i, (s * ρAi i * (s * ρRi i) * |∫ w, w ^ 3 ∂(ν : Measure ℝ)| +
        2 / 9 * (s * ρAi i) ^ 3 * B ^ 3)) *
      Real.exp ((∑ i, (Real.exp (s * ρRi i * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2))) *
      (Real.exp (-(c * g * r ^ 2 / 2)) * (π / (c * g / 2)) ^ ((k : ℝ) / 2) +
        Real.exp (-(c * (g * u₁ ^ 2 / M))) * (π / (2 * π ^ 2 * v)) ^ ((k : ℝ) / 2)) +
    (1 + n * Real.exp (β₀ + β₁ ^ 2 / (4 * (π ^ 2 * lam)))) *
      (Real.exp (-(π ^ 2 * lam * r ^ 2 / 2)) * (π / (π ^ 2 * lam / 2)) ^ ((k : ℝ) / 2))

theorem bandError2_le_U {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (v : ℝ≥0)
    {c u₁ s r g lam M β₀ β₁ : ℝ} (ρAi ρRi b : Fin n → ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hρAi : ∀ i, 0 ≤ ρAi i) (hρRi : ∀ i, 0 ≤ ρRi i) (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hAi : ∀ i, ∑ j, A j i ^ 2 ≤ ρAi i ^ 2) (hRi : ∀ i, ∑ j, R j i ^ 2 ≤ ρRi i ^ 2)
    (hcg : 0 ≤ c * g) :
    bandError2 ν B c u₁ A R a v r g lam M β₀ β₁ b ≤
      bandErrorU ν B c u₁ (k := k) v s r g lam M β₀ β₁ ρAi ρRi b := by
  unfold bandError2 bandErrorU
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
theorem lift_rows_bound (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ} (hc : 0 ≤ c)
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
    (hC : ∀ j, 0 < liftCov ν A R j j) {d : ℝ} (hd : 0 < d)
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
        ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρ ν x
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      bandErrorU ν B c u₁ (k := k) v S r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
          (S * ρA * B + S * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1))) ρAi ρRi b *
          (2 * Real.exp (KR / 2) * Real.exp (1 + BH / 2) * Real.sqrt (π / (cH / 2))) ^ k *
          gaussianOrthantMass H t +
        (Real.sqrt (∑ j, (sample ν n).real {w | |liftVec A R w j - t j| ≤ d}) +
          k * (v / d ^ 2)) +
        Real.sqrt (∫ x, edgeρ ν x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))) *
          (Real.sqrt (∑ j, 2 * d / Real.sqrt (2 * π * liftCov ν A R j j)) + k * (v / d ^ 2)) := by
  intro S b hT hsB hb hsmall
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hε : 0 ≤ bandErrorU ν B c u₁ (k := k) v S r (4 * π ^ 2 * gA) lam (4 * π ^ 2 * ρA ^ 2)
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
    unfold bandErrorU; positivity
  refine lift_edge_unsmoothed2 weights hB hc hdamp A R hv Rm H rs hs hinv hcH hBH hKR hκR hlo hhi
    hr hrlo t h _ ht hε hRQ (fun a ha => ?_) hC hd
  have ha' : ∑ j, a j ^ 2 ≤ S ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact ha
  exact bandHyp2_of_rows hB A R v _ a ρAi ρRi hS0 hρA hρR hρAi hρRi ha' hA hR hAi hRi hT hsB hgA
    hcg hlam hqf hr0 hb hsmall
    (bandError2_le_U A R a v ρAi ρRi b hB hS0 hρAi hρRi ha' hAi hRi hcg.le)

end Section811
end OrdinaryWildThreeHalves
