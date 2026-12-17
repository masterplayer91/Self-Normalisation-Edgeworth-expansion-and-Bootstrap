/-
  A clean form of the per-column (W4) price: in the band `1 ≤ s`, `s³√m₄ ≤ 1` the exponential
  correction is a constant `K_B`, and
  `w4Col ≤ 4 e^{-1/(16A²M)} + 4 e^{K_B} e^{-s²/2} (C_c s (1+s²) m₄ + e^{-cΞ²/4})`.
-/
import SelfNormalized.Section814E2

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The constant in the exponent. -/
def w4K (B : ℝ) : ℝ := B ^ 3 + 4 * B * (B ^ 2 + 1) + 8 * (B ^ 2 + 1) ^ 2 + 1

/-- The constant in front of `s(1+s²)m₄`. -/
def w4Cc (B c : ℝ) : ℝ := 2 * (32 * (B ^ 2 + 1) ^ 2 + 8 * B ^ 2 * (B ^ 2 + 1) ^ 2) / Real.sqrt (c / 2)

theorem w4Col_le {B s c M m₄ Ξ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hs : 1 ≤ s) (hm : 0 ≤ m₄)
    (h3 : s ^ 3 * Real.sqrt m₄ ≤ 1) :
    w4Col B s c M m₄ Ξ ≤ 4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
      4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) *
        (w4Cc B c * (s * (1 + s ^ 2) * m₄) + Real.exp (-(c * Ξ ^ 2 / 4))) := by
  unfold w4Col
  set r := Real.sqrt m₄ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = m₄ := Real.sq_sqrt hm
  have hs0 : 0 ≤ s := by linarith
  have hA : 0 ≤ B ^ 2 + 1 := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
  have q1 : s ^ 2 * r ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hs3 hr0) h3
  have q0 : s * r ≤ 1 := by
    have : s * r ≤ s ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr0
    linarith
  have q2 : s ^ 4 * m₄ ≤ 1 := by
    rw [← hrr]
    have : s ^ 4 * r ^ 2 = (s ^ 2 * r) ^ 2 := by ring
    rw [this]
    have := mul_nonneg (sq_nonneg s) hr0
    nlinarith
  have hexp : s ^ 3 * B ^ 3 * r + 2 * s ^ 2 * (2 * s * B * (B ^ 2 + 1) * r) +
      8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄) + 1 ≤ w4K B := by
    unfold w4K
    have hB3 : 0 ≤ B ^ 3 := by positivity
    have hBA : 0 ≤ B * (B ^ 2 + 1) := by positivity
    have e1 : s ^ 3 * B ^ 3 * r = B ^ 3 * (s ^ 3 * r) := by ring
    have e2 : 2 * s ^ 2 * (2 * s * B * (B ^ 2 + 1) * r) = 4 * (B * (B ^ 2 + 1)) * (s ^ 3 * r) := by
      ring
    have e3 : 8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄) = 8 * (B ^ 2 + 1) ^ 2 * (s ^ 4 * m₄) := by ring
    have hsr : 0 ≤ s ^ 3 * r := by positivity
    have f1 := mul_le_mul_of_nonneg_left h3 hB3
    have f2 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * (B * (B ^ 2 + 1)))
    have f3 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ 8 * (B ^ 2 + 1) ^ 2)
    rw [e1, e2, e3]
    nlinarith
  have hE := Real.exp_le_exp.mpr hexp
  have hbr : 2 * s / Real.sqrt (c / 2) * (32 * ((B ^ 2 + 1) ^ 2 * m₄) +
      2 * (2 * s * B * (B ^ 2 + 1) * r) ^ 2) ≤ w4Cc B c * (s * (1 + s ^ 2) * m₄) := by
    unfold w4Cc
    have hq : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (by linarith)
    have e : 2 * (2 * s * B * (B ^ 2 + 1) * r) ^ 2 = 8 * B ^ 2 * (B ^ 2 + 1) ^ 2 * (s ^ 2 * m₄) := by
      rw [← hrr]; ring
    rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq.le
    have hm' : 0 ≤ (B ^ 2 + 1) ^ 2 * m₄ := by positivity
    have hm'' : 0 ≤ B ^ 2 * (B ^ 2 + 1) ^ 2 * (s ^ 2 * m₄) := by positivity
    have : 2 * s * (32 * ((B ^ 2 + 1) ^ 2 * m₄) + 8 * B ^ 2 * (B ^ 2 + 1) ^ 2 * (s ^ 2 * m₄)) ≤
        2 * (32 * (B ^ 2 + 1) ^ 2 + 8 * B ^ 2 * (B ^ 2 + 1) ^ 2) * (s * (1 + s ^ 2) * m₄) := by
      have : 0 ≤ s * m₄ := mul_nonneg hs0 hm
      have h1 : 0 ≤ (B ^ 2 + 1) ^ 2 * (s * m₄) * s ^ 2 := by positivity
      have h2 : 0 ≤ B ^ 2 * (B ^ 2 + 1) ^ 2 * (s * m₄) := by positivity
      nlinarith
    linarith
  have hX : 0 ≤ 2 * s / Real.sqrt (c / 2) * (32 * ((B ^ 2 + 1) ^ 2 * m₄) +
      2 * (2 * s * B * (B ^ 2 + 1) * r) ^ 2) + Real.exp (-(c * Ξ ^ 2 / 4)) := by positivity
  have hP : 0 ≤ 4 * Real.exp (-(s ^ 2 / 2)) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hE hP
  have k2 := mul_le_mul k1 (add_le_add_right hbr _) hX (by positivity)
  have e4 : 4 * Real.exp (-(s ^ 2 / 2)) * Real.exp (w4K B) *
      (w4Cc B c * (s * (1 + s ^ 2) * m₄) + Real.exp (-(c * Ξ ^ 2 / 4))) =
      4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) *
      (w4Cc B c * (s * (1 + s ^ 2) * m₄) + Real.exp (-(c * Ξ ^ 2 / 4))) := by ring
  linarith

/-- **Sum over columns.** With a uniform `mb₄ ≥ m₄ j` in the band: the strip at the maximum costs
`Σ_j 4e^{-1/(16A²M_j)} + 4e^{K_B}·|T|e^{-s²/2}·(C_c s(1+s²) mb₄ + max_j e^{-cΞ_j²/4})`. -/
theorem sum_w4Col_le {p : ℕ} {B s c : ℝ} (T : Finset (Fin p)) (M m₄ Ξ : Fin p → ℝ) {mb ε : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (hs : 1 ≤ s) (hm : ∀ j ∈ T, 0 ≤ m₄ j) (hmb : ∀ j ∈ T, m₄ j ≤ mb)
    (h3 : s ^ 3 * Real.sqrt mb ≤ 1) (hε : ∀ j ∈ T, Real.exp (-(c * Ξ j ^ 2 / 4)) ≤ ε) :
    ∑ j ∈ T, w4Col B s c (M j) (m₄ j) (Ξ j) ≤
      ∑ j ∈ T, 4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M j)))) +
        4 * Real.exp (w4K B) * (T.card * Real.exp (-(s ^ 2 / 2))) *
          (w4Cc B c * (s * (1 + s ^ 2) * mb) + ε) := by
  have hCc : 0 ≤ w4Cc B c := by unfold w4Cc; positivity
  have hs0 : 0 ≤ s := by linarith
  calc ∑ j ∈ T, w4Col B s c (M j) (m₄ j) (Ξ j)
      ≤ ∑ j ∈ T, (4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M j)))) +
          4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) *
            (w4Cc B c * (s * (1 + s ^ 2) * mb) + ε)) := by
        refine sum_le_sum fun j hj => ?_
        have hmb0 : 0 ≤ mb := (hm j hj).trans (hmb j hj)
        have h3j : s ^ 3 * Real.sqrt (m₄ j) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmb j hj)) (by positivity)) h3
        refine (w4Col_le hB hc hs (hm j hj) h3j).trans ?_
        have hk : 0 ≤ 4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) := by positivity
        have : w4Cc B c * (s * (1 + s ^ 2) * m₄ j) ≤ w4Cc B c * (s * (1 + s ^ 2) * mb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmb j hj) (by positivity)) hCc
        have := mul_le_mul_of_nonneg_left (add_le_add this (hε j hj)) hk
        linarith
    _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring

end Section811
end OrdinaryWildThreeHalves
