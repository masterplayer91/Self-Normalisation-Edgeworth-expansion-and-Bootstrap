/-
  Both exceptional probabilities for the marked and unmarked estimates
  are on the relaxed scale above a common explicit sample-size threshold.
-/
import SelfNormalized.Section816InnerResolved

open Real MeasureTheory Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section811
variable {n p : ℕ} [NeZero n] [NeZero p]

private theorem event_exp_price {a : ℝ} (ha : a ≤ -(8 * logSize n p)) :
    (p : ℝ) * (6 * exp a) ≤ 6 * DoubleWild.rateR n p := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  exact (mul_le_mul (by nlinarith : (p : ℝ) ≤ p ^ 2)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) (by norm_num)) (by positivity)
    (sq_nonneg _)).trans (innerCap_rate n p)

/-- The two scalar conditions are independent of the parent and of the
evaluation level. The multiplier failure set is shared across all levels. -/
theorem InnerCuts.exceptional {ν : ProbabilityMeasure ℝ} {P : ProbabilityMeasure (Vec p)}
    {B C h M κ K M₆ H₀ : ℝ} (R : InnerCuts ν B C h)
    (hH : 1 ≤ H₀) (data : dataClass6 P M κ K M₆) (hloss : M / H₀ ^ 2 ≤ 1 / 8)
    (hs : R.threshold M M₆ * logSize n p ≤ (n : ℝ)) :
    ∃ δ C' c : ℝ, 0 < δ ∧ 0 ≤ C' ∧ 0 < c ∧
      (8192 * (H₀ ^ 2) ^ 2 * logSize n p ≤ (n : ℝ) →
       8 * logSize n p ≤ c * n →
       (sample P n).real (R.gate n P ∩ (Tail.dataBad P H₀)ᶜ)ᶜ ≤ 14 * DoubleWild.rateR n p ∧
       ∀ x ∈ R.gate n P ∩ (Tail.dataBad P H₀)ᶜ,
         let failure := (R.good x)ᶜ ∪ Tail.bad B H₀ x
         (sample ν n).real failure ≤ 12 * DoubleWild.rateR n p ∧
         (∀ w ∉ failure, w ∈ R.good x) ∧
         ∀ s H : ℝ, 1 ≤ s → H₀ ≤ H →
           (1 + s) * (2 / Real.sqrt n * (1 + Tail.inflated B H)) ≤ δ →
           Tail.cost C' s n * (1 + Tail.inflated B H ^ 3) ≤ 2 →
           MarkedTailEnvelope ν x (R.τ n p) s failure (Tail.envelope B C' s H x) ∧
           (∀ j, 0 ≤ Tail.envelope B C' s H x j)) := by
  obtain ⟨δ, C', c, hδ, hc', hc, hm, ht⟩ := R.simultaneous_tails hH data hloss hs
  refine ⟨δ, C', c, hδ, hc', hc, fun ha hb => ⟨?_, ?_⟩⟩
  · have h₀ : 0 < H₀ := by linarith
    have hg : -(n : ℝ) * (1 / 8 : ℝ) ^ 2 / (16 * (H₀ ^ 2) ^ 2) ≤ -(8 * logSize n p) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [event_exp_price hg]
  · intro x hx failure
    obtain ⟨hw, he⟩ := ht x hx
    refine ⟨?_, fun w h => by by_contra h'; exact h (Or.inl h'), he⟩
    have hd : (p : ℝ) * (4 * exp (-(c * n))) ≤ 6 * DoubleWild.rateR n p := by
      refine le_trans ?_ (event_exp_price (neg_le_neg hb))
      exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-(c * n))]) (Nat.cast_nonneg _)
    unfold failure
    linarith
end OrdinaryWildThreeHalves.Section811
