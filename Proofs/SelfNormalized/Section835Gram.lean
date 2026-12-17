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

def fitLine (x w : Fin n → ℝ) (a b : ℝ) := fun i => w i*(x i - a) - b

/-- A single truncated Gram table controls every value of the two
sample means. No independence of the shifts is used here. -/
structure GramTable (J : Finset (Fin n)) (x w : Fin n → ℝ) (a : ℝ) : Prop where
  x2 : (n:ℝ)*3/4 ≤ ∑ i ∈ J, (w i * x i)^2
  w2 : (n:ℝ)*3/4 ≤ ∑ i ∈ J, (w i)^2
  cnt : (n:ℝ)*3/4 ≤ (J.card:ℝ)
  wx : |∑ i ∈ J, w i * x i| ≤ n/8
  w2x : |∑ i ∈ J, (w i)^2 * x i| ≤ n/8
  w : a = 0 ∨ |∑ i ∈ J, w i| ≤ n/8

variable {J I : Finset (Fin n)} {x w : Fin n → ℝ} {a b : ℝ}

theorem gram_cross {z : ℝ} (k : |z| ≤ (n:ℝ)/8) (a b : ℝ) :
    |2*a*b*z| ≤ (n:ℝ)/8*(a^2+b^2) := by
  rw [abs_mul,mul_comm]
  apply mul_le_mul k _ (abs_nonneg _) (by positivity)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a+b)],by nlinarith [sq_nonneg (a-b)]⟩

theorem gram_expand :
    (∑ i ∈ J, fitLine x w a b i ^2) =
    (∑ i ∈ J, (w i*x i)^2) + a^2*(∑ i ∈ J, (w i)^2) + J.card*b^2 -
    2*a*(∑ i ∈ J, (w i)^2*x i) - 2*b*(∑ i ∈ J, w i*x i) +
    2*a*b*(∑ i ∈ J, w i) := by
  rw [show (J.card:ℝ)*b^2 = ∑ _i ∈ J, b^2 by simp]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold fitLine
  ring

theorem GramTable.lower (g : GramTable J x w a) (sub : J ⊆ I) (b : ℝ) :
    (n:ℝ)/2*(1+a^2+b^2) ≤ ∑ i ∈ I, fitLine x w a b i ^ 2 := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [gram_expand]
  have s₁ := (abs_le.mp (gram_cross g.w2x a 1)).2
  have s₂ := (abs_le.mp (gram_cross g.wx b 1)).2
  have s₃ : -((n:ℝ)/8*(a^2+b^2)) ≤ 2*a*b*(∑ i ∈ J, w i) := by
    rcases g.w with h|h
    · rw [h,mul_zero,zero_mul,zero_mul]
      exact neg_nonpos.mpr (by positivity)
    · exact (abs_le.mp (gram_cross h a b)).1
  linarith only [g.x2,mul_le_mul_of_nonneg_left g.w2 (sq_nonneg a),
    mul_le_mul_of_nonneg_right g.cnt (sq_nonneg b),s₁,s₂,s₃]

#print axioms GramTable.lower
end OrdinaryWildThreeHalves.Calibration.Endpoints
