import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

def skewCost (C A H : ℝ) := 1+C^2*A^3*H

theorem cubic_squares (d : Fin n → ℝ) (unit : ∑ i,d i ^ 2 = 1) :
    (∑ i, |d i|^3)^2 ≤ ∑ i, (d i)^4 := by
  have b := sum_mul_sq_le_sq_mul_sq univ (fun i => |d i|) (fun i => |d i|^2)
  simp only [← pow_succ', ← pow_mul, show 2*2=4 by norm_num, sq_abs, unit, one_mul] at b
  simpa [show ∀ i, |d i| ^ 3 = |d i| * d i ^ 2 from fun i => by
    rw [show 3=2+1 by rfl, pow_succ', sq_abs],show ∀ i, |d i| ^ 4 = (d i) ^ 4 from fun i => by
    rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, sq_abs]] using b

/-- Retain the Gaussian exponential and absorb only the cubic correction. -/
theorem skew_absorb (d : Fin n → ℝ) (unit : ∑ i,d i^2 = 1)
    {U : ℝ} (un : 0 ≤ U) (dn : 0 < D) (an : 0 ≤ A)
    (sq : (1+s)^2 ≤ A*D)
    (four : D^3*(∑ i, (d i)^4) ≤ H*(U+1)) :
    C*(1+s)^3*(∑ i, |d i|^3) ≤ skewCost C A H*(1+U) := by
  let z := C*(1+s)^3*(∑ i, |d i|^3)
  have b : z^2 ≤ C^2*A^3*H*(U+1) := by
    calc
      _ = C^2*((1+s)^2)^3*(∑ i, |d i|^3)^2 := by unfold z;ring
      _ ≤ C^2*(A*D)^3*(∑ i, (d i)^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) sq 3) (sq_nonneg C))
          (cubic_squares d unit) (sq_nonneg _) (by positivity)
      _ = C^2*A^3*(D^3*(∑ i, (d i)^4)) := by ring
      _ ≤ C^2*A^3*(H*(U+1)) := mul_le_mul_of_nonneg_left four (by positivity)
      _ = _ := by ring
  unfold skewCost
  change z ≤ _
  nlinarith only [sq_nonneg (z-1),b,un,sq_nonneg z]

theorem leverage {v : ℝ} (dn : 0 < D) (dp : 0 < δ)
    (sq : (1+s)^2 ≤ A*D) (large : A^2*(2*H) ≤ δ^4*D)
    (four : D^3*v^4 ≤ 2*H) : (1+s)*|v| ≤ δ := by
  have h : ((1+s)*|v|)^4 ≤ δ^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < D^3 by positivity)
    calc
      _ = ((1+s)^2)^2*(D^3*v^4) := by rw [mul_pow,show |v|^4 = v^4 by
           rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]];ring
      _ ≤ (A*D)^2*(2*H) := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) sq 2) four (by positivity) (sq_nonneg _)
      _ = A^2*(2*H)*D^2 := by ring
      _ ≤ δ^4*D*D^2 := mul_le_mul_of_nonneg_right large (sq_nonneg D)
      _ = _ := by ring
  by_contra! bad
  exact not_lt.mpr h (pow_lt_pow_left₀ bad dp.le (by norm_num))

#print axioms skew_absorb
#print axioms leverage
end OrdinaryWildThreeHalves.Calibration.Endpoints
