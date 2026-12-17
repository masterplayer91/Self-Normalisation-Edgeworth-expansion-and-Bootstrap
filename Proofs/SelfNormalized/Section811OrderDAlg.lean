/-
  §8.11, the order-`d` Edgeworth polynomial: algebra.
  `lowSum d c = Σ_{|T| ≤ d} Π_{i∈T} cᵢ` is the degree-`d` truncation of `Π(1 + cᵢ)` (it equals the
  paper's `P_d(Σcᵢ)` up to diagonal terms of total size `Σ|cᵢ|²`).
  * `tail_powerset_le`: `Σ_{|T| > d} Π_T xᵢ ≤ e^{θΣx}/θ^{d+1}` for `x ≥ 0`, `θ ≥ 1`;
  * `norm_prod_sub_prod_le`: `‖Π(1+cᵢ+δᵢ) − Π(1+cᵢ)‖ ≤ e^{Σ‖c‖}(e^{Σ‖δ‖} − 1)`;
  * `norm_prod_sub_lowSum_le`: the two combined.
-/
import SelfNormalized.Section811SharpColumns

open Finset Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The degree-`d` truncation of `Π (1 + cᵢ)`. -/
def lowSum {n : ℕ} {R : Type*} [CommRing R] (d : ℕ) (c : Fin n → R) : R :=
  ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ d), ∏ i ∈ T, c i

theorem prod_one_add_le_exp {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, (1 + x i) ≤ Real.exp (∑ i, x i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => by linarith [hx i]) fun i _ => by
    linarith [Real.add_one_le_exp (x i)]

theorem tail_powerset_le {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {θ : ℝ}
    (hθ : 1 ≤ θ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card), ∏ i ∈ T, x i ≤
      Real.exp (θ * ∑ i, x i) / θ ^ (d + 1) := by
  have hθ0 : 0 < θ := by linarith
  rw [le_div_iff₀ (by positivity)]
  have key : ∀ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card),
      (∏ i ∈ T, x i) * θ ^ (d + 1) ≤ ∏ i ∈ T, (θ * x i) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hθ hT.2) (Finset.prod_nonneg fun i _ => hx i)
  calc (∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card), ∏ i ∈ T, x i) *
        θ ^ (d + 1)
      = ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card),
          (∏ i ∈ T, x i) * θ ^ (d + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card), ∏ i ∈ T, (θ * x i) :=
        Finset.sum_le_sum key
    _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset, ∏ i ∈ T, (θ * x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
          Finset.prod_nonneg fun i _ => mul_nonneg hθ0.le (hx i)
    _ = ∏ i, (1 + θ * x i) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (∑ i, θ * x i) := prod_one_add_le_exp _ fun i => mul_nonneg hθ0.le (hx i)
    _ = Real.exp (θ * ∑ i, x i) := by rw [Finset.mul_sum]

theorem norm_prod_sub_prod_le {n : ℕ} (c δ : Fin n → ℂ) :
    ‖∏ i, (1 + c i + δ i) - ∏ i, (1 + c i)‖ ≤
      Real.exp (∑ i, ‖c i‖) * (Real.exp (∑ i, ‖δ i‖) - 1) := by
  classical
  have e : ∏ i, (1 + c i + δ i) = ∑ T ∈ (univ : Finset (Fin n)).powerset,
      (∏ i ∈ T, δ i) * ∏ i ∈ univ \ T, (1 + c i) := by
    rw [← Finset.prod_add]; congr 1; funext i; ring
  have e0 : ∏ i, (1 + c i) = (∏ i ∈ (∅ : Finset (Fin n)), δ i) *
      ∏ i ∈ (univ : Finset (Fin n)) \ ∅, (1 + c i) := by simp
  have hmem : (∅ : Finset (Fin n)) ∈ (univ : Finset (Fin n)).powerset := Finset.empty_mem_powerset _
  rw [e, e0, ← Finset.sum_erase_add _ _ hmem, add_sub_cancel_right]
  have hb : ∀ T ∈ ((univ : Finset (Fin n)).powerset).erase ∅,
      ‖(∏ i ∈ T, δ i) * ∏ i ∈ univ \ T, (1 + c i)‖ ≤
        (∏ i ∈ T, ‖δ i‖) * Real.exp (∑ i, ‖c i‖) := by
    intro T _
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _)
    rw [norm_prod]
    calc ∏ i ∈ univ \ T, ‖1 + c i‖ ≤ ∏ i ∈ univ \ T, (1 + ‖c i‖) :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ =>
            (norm_add_le _ _).trans (by rw [norm_one])
      _ ≤ ∏ i, (1 + ‖c i‖) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ T)]
          have h1 : (1 : ℝ) ≤ ∏ i ∈ T, (1 + ‖c i‖) := by
            have := Finset.prod_le_prod (s := T) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + ‖c i‖)
              (fun _ _ => zero_le_one) (fun i _ => by simp only; linarith [norm_nonneg (c i)])
            simpa using this
          have h0 : 0 ≤ ∏ i ∈ univ \ T, (1 + ‖c i‖) :=
            Finset.prod_nonneg fun i _ => by linarith [norm_nonneg (c i)]
          nlinarith
      _ ≤ Real.exp (∑ i, ‖c i‖) := prod_one_add_le_exp _ fun i => norm_nonneg _
  calc ‖∑ T ∈ ((univ : Finset (Fin n)).powerset).erase ∅,
        (∏ i ∈ T, δ i) * ∏ i ∈ univ \ T, (1 + c i)‖
      ≤ ∑ T ∈ ((univ : Finset (Fin n)).powerset).erase ∅, (∏ i ∈ T, ‖δ i‖) * Real.exp (∑ i, ‖c i‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hb)
    _ = Real.exp (∑ i, ‖c i‖) * (∑ T ∈ ((univ : Finset (Fin n)).powerset).erase ∅,
          ∏ i ∈ T, ‖δ i‖) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
    _ ≤ Real.exp (∑ i, ‖c i‖) * (Real.exp (∑ i, ‖δ i‖) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 := Finset.sum_erase_add _ (fun T => ∏ i ∈ T, ‖δ i‖) hmem
        have h2 : ∑ T ∈ (univ : Finset (Fin n)).powerset, ∏ i ∈ T, ‖δ i‖ = ∏ i, (1 + ‖δ i‖) :=
          (Finset.prod_one_add _).symm
        have h3 := prod_one_add_le_exp (fun i => ‖δ i‖) fun i => norm_nonneg _
        simp only [Finset.prod_empty] at h1
        linarith

theorem norm_lowSum_tail {n : ℕ} (d : ℕ) (c : Fin n → ℂ) {θ : ℝ} (hθ : 1 ≤ θ) :
    ‖∏ i, (1 + c i) - lowSum d c‖ ≤ Real.exp (θ * ∑ i, ‖c i‖) / θ ^ (d + 1) := by
  classical
  have e : ∏ i, (1 + c i) - lowSum d c =
      ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => d < T.card), ∏ i ∈ T, c i := by
    rw [Finset.prod_one_add, lowSum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset (Fin n) => T.card ≤ d)]
    simp only [not_le, add_sub_cancel_left]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq ?_) (tail_powerset_le d (fun i => ‖c i‖) (fun i => norm_nonneg _) hθ)
  exact Finset.sum_congr rfl fun T _ => norm_prod _ _

/-- **Order-`d` product comparison.** -/
theorem norm_prod_sub_lowSum_le {n : ℕ} (d : ℕ) (c δ : Fin n → ℂ) {θ : ℝ} (hθ : 1 ≤ θ) :
    ‖∏ i, (1 + c i + δ i) - lowSum d c‖ ≤
      Real.exp (∑ i, ‖c i‖) * (Real.exp (∑ i, ‖δ i‖) - 1) +
        Real.exp (θ * ∑ i, ‖c i‖) / θ ^ (d + 1) := by
  have := norm_add_le (∏ i, (1 + c i + δ i) - ∏ i, (1 + c i)) (∏ i, (1 + c i) - lowSum d c)
  rw [sub_add_sub_cancel] at this
  exact this.trans (add_le_add (norm_prod_sub_prod_le c δ) (norm_lowSum_tail d c hθ))

end Section811
end OrdinaryWildThreeHalves
