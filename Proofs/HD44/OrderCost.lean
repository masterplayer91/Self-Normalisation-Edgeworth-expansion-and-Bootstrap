import HD44.HighFrequency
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

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

theorem cutoff_log (h : goalRate n p < exp (-Z)^4) : Z < logInv n p := by
  rw [← rate_eq] at h
  have e : eps n p < exp (-Z) :=
    lt_of_not_ge fun g => not_le_of_gt h (pow_le_pow_left₀ (exp_pos _).le g 4)
  have z := Real.log_lt_log eps_pos e
  rw [Real.log_exp] at z
  unfold logInv
  linarith

theorem scale_sq : eps n p ^ 2 * n = Dsize n p ^ 3 := by
  rw [eps, ← mu_sq]
  ring

theorem log_dim_room :
    2*logInv n p ≤ log n ∧ 2*logInv n p+1 ≤ Dsize n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ep := eps_pos (n:=n) (p:=p)
  have lp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast NeZero.pos p)
  have a := Real.log_nonneg (one_le_pow₀ (size_lb (n:=n) (p:=p)) (n:=3))
  rw [← scale_sq, Real.log_mul (by positivity) np.ne', Real.log_pow] at a
  norm_num at a
  unfold logInv Dsize
  constructor <;> linarith

theorem small_order (z : 2 ≤ logInv n p) (h : k ≤ order n p) :
    2 ≤ n ∧ (k:ℝ) ≤ 2*logInv n p ∧ (k:ℝ) ≤ Dsize n p ∧ eps n p ≤ 1 := by
  obtain ⟨a,b⟩ := log_dim_room (n:=n) (p:=p)
  have e : 2 ≤ n := by
    by_contra! g
    have v := NeZero.pos n
    have ne : n = 1 := by omega
    rw [show (n:ℝ) = 1 by exact_mod_cast ne, Real.log_one] at a
    linarith
  have ka : (k:ℝ) ≤ (⌈logInv n p⌉₊:ℝ) + 1 := by exact_mod_cast h.trans (order_bounds n p).2
  have kl : (k:ℝ) ≤ 2*logInv n p := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ logInv n p by linarith)]
  refine ⟨e,kl,by linarith,?_⟩
  by_contra! f
  unfold logInv at z
  linarith [Real.log_nonneg f.le]

theorem order_cost (z : 2 ≤ logInv n p) (f : 0 ≤ F) (hz : 192*F ≤ logInv n p)
    (h : k ≤ order n p) : F*(k:ℝ)^3 * eps n p ≤ 1 := by
  have hl := (small_order z h).2.1
  have un : 0 ≤ logInv n p := by linarith
  have l := Real.pow_div_factorial_le_exp (logInv n p) un 4
  norm_num [Nat.factorial] at l
  have a : F*(k:ℝ)^3 ≤ exp (logInv n p) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3) f).trans ?_
    linarith only [l,mul_le_mul_of_nonneg_right hz (pow_nonneg un 3)]
  rw [logInv, Real.exp_neg, Real.exp_log eps_pos] at a
  rw [← one_div] at a
  exact (le_div_iff₀ eps_pos).mp a

end Cubic
end Uniform
end HD44.Six
