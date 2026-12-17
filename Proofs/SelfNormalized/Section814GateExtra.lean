/-
  The (W2) gate intersected with an extra good set `G'` of data (for instance a Markov event for
  the restoration envelope of marked columns, Lemma 8.13.4). The failure probabilities add.
-/
import SelfNormalized.Section814ColumnGate

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace DoubleWild

/-- **Theorem 4.2, relaxed rate, on the gate intersected with an extra good set.** -/
theorem abs_e2_le_relaxed_extra {n p : ℕ} [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a Cc : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η))
    {m m' : ℕ} {V Gs : ℝ} (wt : Fin m → ℝ) (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ)
    (g : Fin m' → Vec p → ℝ) (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
    (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)
    (I : Finset (Fin n)) {Wt Wt' G S2 m₀ Ce : ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) (hm₀ : 0 < m₀)
    (G' : Set (Rows n p)) (hG' : (sample P n).real G'ᶜ ≤ Ce * rateR n p)
    (J : GatedInputs P ν η a (rateR n p) Cc
      ({x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∩ G')) :
    |doubleCoverage (n := n) P ν η a - a| ≤
      ((Wt * S2 + Wt' * G) / m₀ + Ce + 2 * Cc) * rateR n p := by
  have hfail := Section813.gate_fail_W2_rate P wt f wt' g fm fb gm g0 gb I hwt hwt' hWt hWt'
    hS hS0 hG hG0 hm₀
  have hC : 0 ≤ (Wt * S2 + Wt' * G) / m₀ := by
    have h1 : 0 ≤ Wt := le_trans (Finset.sum_nonneg fun k _ => hwt k) hWt
    have h2 : 0 ≤ Wt' := le_trans (Finset.sum_nonneg fun j _ => hwt' j) hWt'
    positivity
  have hfail1 : (sample P n).real {x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}ᶜ ≤
      (Wt * S2 + Wt' * G) / m₀ * rateR n p :=
    hfail.trans (mul_le_mul_of_nonneg_left (rate2_le_rateR n p) hC)
  have hfail' : (sample P n).real
      ({x | Section813.W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀} ∩ G')ᶜ ≤
      ((Wt * S2 + Wt' * G) / m₀ + Ce) * rateR n p := by
    rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add hfail1 hG'
  exact abs_e2_le_of_signedInputs hη ha (J.toSignedInputs hfail')

end DoubleWild
end OrdinaryWildThreeHalves
