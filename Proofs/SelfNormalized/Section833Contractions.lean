import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- Absolute coefficient mass and contraction of a finite tensor.
Repeated coordinate indices are allowed. -/
def mass (a : ι → ℝ) := ∑ j, |a j|
def applySum (a v : ι → ℝ) := ∑ j, a j * v j

def fourthMass (a m : ι → ℝ) := ∑ j, |a j| * m j ^ 4

theorem mass_nn (a : ι → ℝ) : 0 ≤ mass a := sum_nonneg fun _ _ => abs_nonneg _
theorem fourth_nn (a m : ι → ℝ) : 0 ≤ fourthMass a m :=
  sum_nonneg fun _ _ => by positivity

theorem weighted_cauchy (a v w : ι → ℝ) :
    (∑ j, |a j| * (v j * w j))^2 ≤
      (∑ j, |a j| * (v j)^2) * (∑ j, |a j| * (w j)^2) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun j => √|a j| * v j) (fun j => √|a j| * w j)
  have eq (j) : √|a j| * v j * (√|a j| * w j) = |a j| * (v j*w j) := by
    rw [mul_mul_mul_comm,←sq,sq_sqrt (abs_nonneg _)]
  simp_rw [eq,mul_pow,sq_sqrt (abs_nonneg _)] at c
  exact c

theorem second_mass (a m : ι → ℝ) (unit : mass a ≤ 1) :
    (∑ j, |a j| * m j ^ 2)^2 ≤ fourthMass a m := by
  have c := weighted_cauchy a (fun _ => 1) (fun j => m j^2)
  simp only [one_mul,one_pow,mul_one,←pow_mul] at c
  exact c.trans (mul_le_of_le_one_left (fourth_nn a m) unit)

theorem contract_abs (a m v : ι → ℝ) (h : ∀ j, |v j| ≤ m j) :
    |applySum a v| ≤ ∑ j, |a j| * m j := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem quadratic_bound (a m v : ι → ℝ) (unit : mass a ≤ 1)
    (dom : ∀ j, |v j| ≤ m j ^ 2) : applySum a v ^ 2 ≤ fourthMass a m := by
  exact (sq_le_sq.mpr ((contract_abs a _ v dom).trans (le_abs_self _))).trans
    (second_mass a m unit)

theorem cubic_bound (a m v : ι → ℝ) (unit : mass a ≤ 1)
    (dom : ∀ j, |v j| ≤ m j ^ 3) : applySum a v ^ 4 ≤ fourthMass a m ^ 3 := by
  have c := weighted_cauchy a m (fun j => m j ^ 2)
  simp_rw [show ∀ j, m j * m j^2 = m j^3 from fun j => by ring,
    show ∀ j, (m j^2)^2 = m j^4 from fun j => by ring] at c
  have e := (sq_le_sq.mpr ((contract_abs a _ v dom).trans (le_abs_self _))).trans c
  have f := pow_le_pow_left₀ (sq_nonneg _) e 2
  rw [mul_pow] at f
  rw [show (4:ℕ)=2*2 by decide, pow_mul]
  exact f.trans ((mul_le_mul_of_nonneg_right (second_mass a m unit)
    (sq_nonneg (fourthMass a m))).trans_eq (by ring))

#print axioms cubic_bound

end OrdinaryWildThreeHalves.Calibration
