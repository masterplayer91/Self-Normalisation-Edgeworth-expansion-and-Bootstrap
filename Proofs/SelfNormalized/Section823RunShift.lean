import SelfNormalized.Section823RunUniform
import Mathlib.Data.Nat.Choose.Cast
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

/-- The reference terms for the fitted level in §8.23, corresponding
to zero, one and two omissions. H₄ is the degree-four contraction and
H₃₃ is the iterated degree-three contraction before its counting factor.
The last two inequalities are the first-order variation estimates in
the physical variance parameter z=1/n. -/
def RowApproximation (n : ℕ) (v k₀ k₄ k₃₃ K E : ℝ) : Prop :=
  ∃ H₀ H₄ H₃₃ : ℝ,
    |v - (H₀ + (n:ℝ)/n^2 * H₄ + (n.choose 2 : ℝ)/n^3 * H₃₃)| ≤ E ∧
    |H₀ - k₀/n| ≤ E ∧ |H₄ - k₄| ≤ K/n ∧ |H₃₃ - 2*k₃₃| ≤ K/n

/-- In particular, charging the two-row term as if repetitions were
allowed would miss exactly k₃₃/n². The estimate also holds when n=1. -/
theorem row_bias [NeZero n] {v k₀ k₄ k₃₃ K E : ℝ}
    (h : RowApproximation n v k₀ k₄ k₃₃ K E) :
    |v - (k₀ + k₄ + k₃₃)/n| ≤ 2*E + (3*K/2 + |k₃₃|)/(n:ℝ)^2 := by
  obtain ⟨H₀,H₄,H₃₃,rem,base,one,two⟩ := h
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sn : 0 ≤ (n.choose 2 : ℝ)/(n:ℝ)^3 := by positivity
  have le : (n.choose 2 : ℝ)/(n:ℝ)^3 ≤ 1/(2*(n:ℝ)) := by
    rw [Nat.cast_choose_two, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (n:ℝ)]
  have e₄ : |(n:ℝ)/n^2*(H₄-k₄)| ≤ K/(n:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)/n^2 by positivity)]
    refine (mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (n:ℝ)/n^2)).trans_eq ?_
    field_simp
    ring
  have e₃₃ : |(n.choose 2:ℝ)/n^3*(H₃₃-2*k₃₃)| ≤ K/(2*(n:ℝ)^2) := by
    rw [abs_mul, abs_of_nonneg sn]
    refine (mul_le_mul le two (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    left
    ring
  have adjust :
      (n:ℝ)/n^2 * k₄ + (n.choose 2:ℝ)/n^3 * (2*k₃₃) =
      (k₄+k₃₃)/(n:ℝ) - k₃₃/(n:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    field_simp
    ring
  have extra : |k₃₃/(n:ℝ)^2| ≤ |k₃₃|/(n:ℝ)^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  rw [div_eq_mul_inv (3*K/2 + _), add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [show (3*K/2)/(n:ℝ)^2 = K/(n:ℝ)^2 + K/(2*(n:ℝ)^2) by ring]
  simp only [abs_le] at rem base e₄ e₃₃ extra ⊢
  simp only [add_div] at adjust ⊢
  constructor <;> linarith only [rem.1,rem.2,base.1,base.2,e₄.1,e₄.2,
    e₃₃.1,e₃₃.2,extra.1,extra.2,adjust]

/-- Apply the omission calculation to the raw CDF and to the signed
mass of the moving strip separately. The two leading coefficients
cancel. All constants here are explicit and the count correction is
charged for both expansions. -/
theorem bias_of_rows [NeZero n] [NeZero p] (P : RowLaw p) (a : ℝ)
    (h : Rows n p → ℝ) (meas : Measurable h) {k₀ k₄ k₃₃ K E : ℝ}
    (raw : RowApproximation n
      ((Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | rawRank x ≤ a} - a) k₀ k₄ k₃₃ K E)
    (move : RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) K E) :
    |(Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
      {x | rawRank x ≤ a - h x} - a| ≤ 4*E + (3*K + 2*|k₃₃|)/(n:ℝ)^2 := by
  have r := row_bias raw
  have m := row_bias move
  rw [← sub_add_eq_sub_sub] at r
  rw [show -k₀ + -k₄ + -k₃₃ = -(k₀+k₄+k₃₃) by ring,
    neg_div, sub_neg_eq_add, abs_neg] at m
  exact (fitted_bias P a h meas ((k₀+k₄+k₃₃)/n)).trans
    ((add_le_add r m).trans_eq (by ring))

end SelfNormalized.TwoRunBounds
end
