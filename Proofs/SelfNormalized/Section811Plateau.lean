/-
  §8.11, the damping plateau for the lifted sample transform (Lemma 8.11.1 at all frequencies).
  * `sum_min_ge`: if `Σ xᵢ ≥ S` and every `xᵢ ≤ X`, then `Σ min(xᵢ, U) ≥ min(S, S·U/X)`;
  * `lift_plateau_envelope`: with all-frequency row damping (`allv_damping`), the Gram bound
    `g‖ξ‖² ≤ Σβᵢ²` and the row bound `βᵢ² ≤ M‖ξ‖²`,
    `‖T_lift(ξ)‖ ≤ e^{qf(a)/2} K (e^{-cg‖ξ‖²} + e^{-c g u₁²/M})`.
-/
import SelfNormalized.Section811LiftEnvelope
import SelfNormalized.Section811AllV

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem sum_min_ge {n : ℕ} (x : Fin n → ℝ) {S X U : ℝ} (hx : ∀ i, 0 ≤ x i) (hS : S ≤ ∑ i, x i)
    (hX : ∀ i, x i ≤ X) (hXp : 0 < X) (hU : 0 ≤ U) :
    min S (S * U / X) ≤ ∑ i, min (x i) U := by
  by_cases h : X ≤ U
  · have : ∑ i, min (x i) U = ∑ i, x i :=
      Finset.sum_congr rfl fun i _ => min_eq_left ((hX i).trans h)
    rw [this]; exact (min_le_left _ _).trans hS
  · push_neg at h
    have hr : U / X ≤ 1 := (div_le_one hXp).mpr h.le
    have hr0 : 0 ≤ U / X := div_nonneg hU hXp.le
    have key : ∀ i, x i * (U / X) ≤ min (x i) U := fun i => le_min
      (mul_le_of_le_one_right (hx i) hr)
      (by
        calc x i * (U / X) ≤ X * (U / X) := mul_le_mul_of_nonneg_right (hX i) hr0
          _ = U := by field_simp)
    calc min S (S * U / X) ≤ S * U / X := min_le_right _ _
      _ = S * (U / X) := by ring
      _ ≤ (∑ i, x i) * (U / X) := mul_le_mul_of_nonneg_right hS hr0
      _ = ∑ i, x i * (U / X) := Finset.sum_mul _ _ _
      _ ≤ ∑ i, min (x i) U := Finset.sum_le_sum fun i _ => key i

theorem exp_neg_min_le {c a b : ℝ} :
    Real.exp (-(c * min a b)) ≤ Real.exp (-(c * a)) + Real.exp (-(c * b)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; linarith [Real.exp_pos (-(c * b))]
  · rw [min_eq_right h]; linarith [Real.exp_pos (-(c * a))]

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

/-- **Plateau envelope** of the lifted sample transform at every frequency. -/
theorem lift_plateau_envelope (weights : weightClass ν B) (hB : 0 ≤ B) {T c u₁ : ℝ} (hc : 0 ≤ c)
    (hdamp : ∀ t, |t| ≤ T → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    {k n : ℕ} (A R : Fin k → Vec n) (a : Fin k → ℝ) (hαT : ∀ i, |∑ j, a j * A j i| ≤ T)
    (hα : ∀ i, |∑ j, a j * A j i| * B ≤ 1) {g M : ℝ} (hM : 0 < M)
    (ξ : EuclideanSpace ℝ (Fin k))
    (hgram : g * ‖ξ‖ ^ 2 ≤ ∑ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2)
    (hrow : ∀ i, (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2 ≤ M * ‖ξ‖ ^ 2) :
    ‖∫ w, ((1 : ℝ) : ℂ) * Complex.exp (∑ j, ((a j : ℂ) - 2 * π * ξ j * I) *
        (liftVec A R w j : ℂ)) ∂sample ν n‖ ≤
      Real.exp (qf (liftCov ν A R) a / 2) *
        ((tiltExcess ν B A R a *
          Real.exp ((∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) *
            Real.exp (c * u₁ ^ 2))) *
          (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (g * u₁ ^ 2 / M))))) := by
  rw [lift_transform_cRow]
  set δ : Fin n → ℝ := fun i => ∑ j, (-(2 * π * ξ j)) * R j i
  have hδ : ∀ i, |δ i| ≤ ∑ l, |δ l| := fun i =>
    Finset.single_le_sum (f := fun l => |δ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ i)
  refine (vector_damping weights hB hc (v₀ := ∑ l, |δ l|)
    (fun t ht u v _ => hdamp t ht u v) _ _ _ _ hαT hδ).trans ?_
  set S := ∑ i, min ((∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (u₁ ^ 2)
  set Gm := (∑ i, (Real.exp (|∑ j, a j * R j i| * (B ^ 2 + 1)) - 1)) * Real.exp (c * u₁ ^ 2)
  have hP := prod_tiltNorm_qf weights A R a hα
  have hlow : min (g * ‖ξ‖ ^ 2) (g * u₁ ^ 2 / M) ≤ S := by
    by_cases hξ : ξ = 0
    · subst hξ
      have : min (g * ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2) (g * u₁ ^ 2 / M) ≤ 0 :=
        (min_le_left _ _).trans (by simp)
      exact this.trans (Finset.sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _))
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hX : 0 < M * ‖ξ‖ ^ 2 := by positivity
      have := sum_min_ge (fun i => (∑ j, (-(2 * π * ξ j)) * A j i) ^ 2) (U := u₁ ^ 2)
        (fun i => sq_nonneg _) hgram hrow hX (sq_nonneg _)
      refine le_trans (le_of_eq ?_) this
      congr 1; field_simp; ring
  have e1 : Real.exp (-(c * S) + Gm) ≤
      Real.exp Gm * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (g * u₁ ^ 2 / M)))) := by
    rw [add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc Real.exp (-(c * S)) ≤ Real.exp (-(c * min (g * ‖ξ‖ ^ 2) (g * u₁ ^ 2 / M))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hlow hc))
      _ ≤ _ := by
          have := exp_neg_min_le (c := c) (a := g * ‖ξ‖ ^ 2) (b := g * u₁ ^ 2 / M)
          simpa [mul_assoc] using this
  calc (∏ i, tiltNorm ν (∑ j, a j * A j i)) * Real.exp (-(c * S) + Gm)
      ≤ (Real.exp (qf (liftCov ν A R) a / 2) * tiltExcess ν B A R a) *
          (Real.exp Gm * (Real.exp (-(c * g * ‖ξ‖ ^ 2)) + Real.exp (-(c * (g * u₁ ^ 2 / M))))) :=
        mul_le_mul hP e1 (Real.exp_pos _).le (by unfold tiltExcess; positivity)
    _ = _ := by ring

end Section811
end OrdinaryWildThreeHalves
