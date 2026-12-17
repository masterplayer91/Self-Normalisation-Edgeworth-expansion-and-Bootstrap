/-
  Theorem 4.2 at the relaxed rate `rateR n p = D²/n + (1 + log p)³/n` (Debraj's decision,
  2026-12-10): the gated wiring with `r = rateR`. The gate-failure cost `O(D²/n)` is at most
  `O(rateR)`.
-/
import SelfNormalized.Section813Assembly

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace DoubleWild

variable {n p : ℕ}

/-- The relaxed rate `D²/n + L³/n`, `L = 1 + log p`. -/
def rateR (n p : ℕ) : ℝ := rate2 n p + (1 + log p) ^ 3 / n

theorem rate2_le_rateR (n p : ℕ) [NeZero p] : rate2 n p ≤ rateR n p := by
  unfold rateR
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have : 0 ≤ (1 + log p) ^ 3 / n := div_nonneg (pow_nonneg (by linarith [log_nonneg hp]) 3)
    (Nat.cast_nonneg n)
  linarith

/-- **Theorem 4.2 on the (W2) gate at the relaxed rate.** -/
theorem abs_e2_le_relaxed [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a Cc : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η))
    {m m' : ℕ} {V Gs : ℝ} (wt : Fin m → ℝ) (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ)
    (g : Fin m' → Vec p → ℝ) (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
    (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)
    (I : Finset (Fin n)) {Wt Wt' G S2 m₀ : ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) (hm₀ : 0 < m₀)
    (J : GatedInputs P ν η a (rateR n p) Cc
      {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}) :
    |doubleCoverage (n := n) P ν η a - a| ≤ ((Wt * S2 + Wt' * G) / m₀ + 2 * Cc) * rateR n p := by
  have hfail := Section813.gate_fail_W2_rate P wt f wt' g fm fb gm g0 gb I hwt hwt' hWt hWt'
    hS hS0 hG hG0 hm₀
  have hC : 0 ≤ (Wt * S2 + Wt' * G) / m₀ := by
    have h1 : 0 ≤ Wt := le_trans (Finset.sum_nonneg fun k _ => hwt k) hWt
    have h2 : 0 ≤ Wt' := le_trans (Finset.sum_nonneg fun j _ => hwt' j) hWt'
    positivity
  have hfail' : (sample P n).real {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}ᶜ ≤
      (Wt * S2 + Wt' * G) / m₀ * rateR n p :=
    hfail.trans (mul_le_mul_of_nonneg_left (rate2_le_rateR n p) hC)
  exact abs_e2_le_of_signedInputs hη ha (J.toSignedInputs hfail')

end DoubleWild
end OrdinaryWildThreeHalves
