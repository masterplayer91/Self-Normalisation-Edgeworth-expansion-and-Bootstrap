/-
  Deletion indicators as row-quadratic widths. A column is omitted iff it has a `t₂` hit, two `t₁`
  hits, or middle mass above `h`; hence
  `1{omitted} ≤ Σᵢ hit t₂ + (Σᵢ hit t₁ / 2)² + Σᵢ middle / h`.
  Also: weighted sums of row-quadratic widths are row-quadratic widths (`rqFull_wsum`).
-/
import SelfNormalized.Section814ILMaj
import SelfNormalized.Section814DoubleDel

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ} {ι : Type*} [Fintype ι]

theorem hit_nonneg (t x : ℝ) : 0 ≤ hit t x := by unfold hit; split_ifs <;> norm_num
theorem middle_nonneg (n : ℕ) (t₀ t₁ x : ℝ) : 0 ≤ middle n t₀ t₁ x := by
  unfold middle; split_ifs <;> positivity

open scoped Classical in
theorem omitted_ind_le (y : Vec n) {t₀ t₁ t₂ h : ℝ} (hh : 0 < h) :
    (if omitted y t₀ t₁ t₂ h then (1 : ℝ) else 0) ≤
      ∑ i, (hit t₂ (y i) + middle n t₀ t₁ (y i) / h) + (∑ i, hit t₁ (y i) / 2) ^ 2 := by
  have h2 : 0 ≤ ∑ i, hit t₂ (y i) := sum_nonneg fun i _ => hit_nonneg _ _
  have hm : 0 ≤ ∑ i, middle n t₀ t₁ (y i) := sum_nonneg fun i _ => middle_nonneg _ _ _ _
  have hmh : 0 ≤ (∑ i, middle n t₀ t₁ (y i)) / h := div_nonneg hm hh.le
  have e : ∑ i, (hit t₂ (y i) + middle n t₀ t₁ (y i) / h) =
      ∑ i, hit t₂ (y i) + (∑ i, middle n t₀ t₁ (y i)) / h := by
    rw [sum_add_distrib, sum_div]
  rw [e]
  have hsq : 0 ≤ (∑ i, hit t₁ (y i) / 2) ^ 2 := sq_nonneg _
  split_ifs with ho
  · rcases ho with h1 | h1 | h1
    · linarith
    · have : 1 ≤ ∑ i, hit t₁ (y i) / 2 := by rw [← sum_div]; linarith
      nlinarith
    · have : 1 < (∑ i, middle n t₀ t₁ (y i)) / h := by rw [lt_div_iff₀ hh]; linarith
      linarith
  · linarith

/-- **Weighted sums of row-quadratic widths.** -/
theorem rqFull_wsum {τ : Type*} [Fintype τ] (W : τ → ℝ) (hW : ∀ t, 0 ≤ W t)
    (ψ : τ → Fin n → ℝ → ℝ) (φ : τ → ι → Fin n → ℝ → ℝ) (w : Vec n) :
    ∑ t, W t * rqFull (ψ t) (φ t) w =
      rqFull (fun i y => ∑ t, W t * ψ t i y)
        (fun (q : τ × ι) i y => Real.sqrt (W q.1) * φ q.1 q.2 i y) w := by
  unfold rqFull
  rw [Fintype.sum_prod_type]
  simp only [mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [sum_comm]
  · refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
    rw [← mul_sum, mul_pow, Real.sq_sqrt (hW t)]

end Section811
end OrdinaryWildThreeHalves
