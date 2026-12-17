/-
  Marked columns (some entry above `τ₂`) and the uniform strip width. The strip at the maximum
  splits into unmarked columns, bounded by (W4) (`stripMax_unmarked`), and marked columns, whose
  strip probabilities are bounded by a named envelope (`MarkedStripEnvelope`; paper: Lemma 8.13.4,
  the terminal scalar self-normalized large-deviation bound [10] after deleting the marked rows,
  together with the lift tail of the same column). The result `Xs` is uniform in the good outer
  multipliers and in the level.
-/
import SelfNormalized.Section814Unmarked

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- A column is marked if one of its entries exceeds `τ` in absolute value. -/
def marked {p : ℕ} (x : Rows n p) (τ : ℝ) (j : Fin p) : Prop := ∃ i, τ < |x i j|

open Classical in
theorem stripMax_split {p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (τ : ℝ) (y : Rows n p)
    (s : ℝ) (S : Finset (Fin p)) :
    stripMax ν y s S = stripMax ν y s (S.filter fun j => ¬ marked x τ j) +
      ∑ j ∈ S.filter (fun j => marked x τ j), (sample ν n).real (stripSet y s j) := by
  unfold stripMax
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not S (fun j => marked x τ j) _).symm

/-- **Named input (Lemma 8.13.4 / [10]).** For good outer multipliers and levels near `t`, the strip
probability of a marked column is at most `env j`. -/
def MarkedStripEnvelope {p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (τ t Rs : ℝ)
    (bad : Set (Vec n)) (env : Fin p → ℝ) : Prop :=
  ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → ∀ j, marked x τ j →
    (sample ν n).real (stripSet (resample x w) s j) ≤ env j

open Classical in
/-- **Uniform strip width.** -/
theorem stripMax_uniform {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 < B) (x : Rows n p) (hn : 0 < n) {τ₂ e₀ c u₁ T₀ mb t Rs : ℝ} (hτ₂ : 0 < τ₂) (he₀ : 0 < e₀)
    (bad : Set (Vec n)) (env : Fin p → ℝ) (henv0 : ∀ j, 0 ≤ env j)
    (H : MarkedStripEnvelope ν x τ₂ t Rs bad env)
    (hen : ∀ j, ¬ marked x τ₂ j → n * e₀ ≤ ∑ i, dev x i j ^ 2)
    (hc : 0 < c) (hu₁ : 0 < u₁)
    (hw : ∀ w ∉ bad, ∀ i, |w i| ≤ B)
    (hQ : ∀ w ∉ bad, ∀ j, ¬ marked x τ₂ j → |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ w ∉ bad, ∀ j, ¬ marked x τ₂ j → |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM4 : 64 * B ^ 2 * τ₂ ^ 2 / (n * e₀) ≤ 1 / 4)
    (hlev : ∀ s, |s - t| ≤ Rs → 1 ≤ s ∧
      s * Real.sqrt (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) ≤ T₀ ∧
      s * Real.sqrt (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) * B ≤ 1 ∧
      2 * s ^ 2 * (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) * (B ^ 2 + 1) ≤ 1 / 2 ∧
      s ^ 3 * Real.sqrt mb ≤ 1)
    (hmb : ∀ j, ¬ marked x τ₂ j →
      128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n ≤ mb)
    (hmb0 : 0 ≤ mb) {Xu : ℝ}
    (hXu : ∀ s, |s - t| ≤ Rs → (4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 *
        (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)))))) +
      4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) *
        (w4Cc B c * (s * (1 + s ^ 2) * mb) +
          Real.exp (-(c * (u₁ ^ 2 / (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀))) / 4)))) ≤ Xu)
    (hXu0 : 0 ≤ Xu)
    (w : Vec n) (hwb : w ∉ bad) (s : ℝ) (hs : |s - t| ≤ Rs) (S : Finset (Fin p)) :
    stripMax ν (resample x w) s S ≤
      p * Xu + ∑ j ∈ univ.filter (fun j => marked x τ₂ j), env j := by
  obtain ⟨hs1, hT₀, hτB, hsM, h3⟩ := hlev s hs
  rw [stripMax_split ν x τ₂ (resample x w) s S]
  set U := S.filter fun j => ¬ marked x τ₂ j
  have hU := stripMax_unmarked ν weights hB x w s U hn hτ₂ he₀
    (fun j hj i => by
      have := (Finset.mem_filter.mp hj).2
      simp only [marked, not_exists, not_lt] at this
      exact this i)
    (fun j hj => hen j (Finset.mem_filter.mp hj).2) hs1 hc hu₁ (hw w hwb)
    (fun j hj => hQ w hwb j (Finset.mem_filter.mp hj).2)
    (fun j hj => hL w hwb j (Finset.mem_filter.mp hj).2) hdampT hM4 hT₀ hτB hsM
    (fun j hj => hmb j (Finset.mem_filter.mp hj).2) h3
  have hcard : (U.card : ℝ) ≤ p := by
    have := Finset.card_le_univ U
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : stripMax ν (resample x w) s U ≤ p * Xu :=
    hU.trans (mul_le_mul hcard (hXu s hs) (by
      have := Real.exp_pos (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀))))))
      have := Real.exp_pos (w4K B)
      have := Real.exp_pos (-(s ^ 2 / 2))
      have hCc : 0 ≤ w4Cc B c := by unfold w4Cc; positivity
      have : 0 ≤ s * (1 + s ^ 2) * mb := by
        have : 0 ≤ s := by linarith
        positivity
      positivity) (Nat.cast_nonneg _))
  have h2 : ∑ j ∈ S.filter (fun j => marked x τ₂ j), (sample ν n).real (stripSet (resample x w) s j) ≤
      ∑ j ∈ univ.filter (fun j => marked x τ₂ j), env j := by
    calc _ ≤ ∑ j ∈ S.filter (fun j => marked x τ₂ j), env j :=
          sum_le_sum fun j hj => H w hwb s hs j (Finset.mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
          fun j _ _ => henv0 j
  linarith

end Section811
end OrdinaryWildThreeHalves
