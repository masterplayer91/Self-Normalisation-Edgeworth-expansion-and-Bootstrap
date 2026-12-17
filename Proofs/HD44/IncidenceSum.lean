import HD44.Selection
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

/-- The derivative of the truncated exponential, including the empty truncation. -/
theorem marked_series (xp : 0 ≤ x) (m : ℕ) :
    ∑ i ∈ range m, (i:ℝ)*(x^i/(i.factorial:ℝ)) ≤ x*exp x := by
  cases m with
  | zero => simp [mul_nonneg xp (exp_pos x).le]
  | succ m =>
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg xp m) xp)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have fp : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
    apply le_of_eq
    have ip : 0 < (i:ℝ)+1 := by positivity
    field_simp
    ring
/-- Error accounting after marking one label occurrence. -/
theorem incidence_series (xp : 0 ≤ x) (m : ℕ) :
    ∑ i ∈ range m, (1+(i:ℝ))*(x^i/(i.factorial:ℝ)) ≤ exp (2*x) := by
  simp_rw [add_mul,one_mul]
  rw [sum_add_distrib]
  refine (add_le_add (Real.sum_le_exp_of_nonneg xp m) (marked_series xp m)).trans ?_
  rw [two_mul,exp_add]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos x).le]

theorem contracted_series {z : ℕ → ℂ} (bp : 0 ≤ B) (rp : 0 ≤ R)
    (k m : ℕ)
    (cap : ∀ i ∈ range m, ‖z i‖ ≤
        ((k:ℝ)^4 * R) * ((1+(i:ℝ))*((B*k)^i/(i.factorial:ℝ)))) :
    ‖∑ i ∈ range m, z i‖ ≤ exp (4+2*B)^k * R := by
  refine (norm_sum_le _ _).trans ((sum_le_sum cap).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (incidence_series (by positivity : 0 ≤ B*k) m)
    (by positivity : 0 ≤ (k:ℝ)^4*R)).trans ?_
  have hk : (k:ℝ) ≤ exp k := by linarith [Real.add_one_le_exp (k:ℝ)]
  calc
    _ ≤ (exp k)^4 * R * exp (2*(B*k)) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_right_comm, ← exp_add]
      push_cast
      ring_nf
end Uniform
end HD44.Six
