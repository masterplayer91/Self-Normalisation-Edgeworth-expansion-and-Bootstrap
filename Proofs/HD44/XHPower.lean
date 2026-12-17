import HD44.XRDef
import HD44.MarkLFAnalytic
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable [NeZero n] {x y z : ℂ}

theorem power_cap (ap : 1/2 ≤ A) (ln : 0 ≤ L) (hx : (n:ℝ)*(‖x‖-A) ≤ L) :
    ‖x‖ ≤ A * exp (2*L/n) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*L/n)) (by linarith : 0 ≤ A))
  rw [mul_add,←mul_div_assoc,mul_one,←sub_le_iff_le_add,le_div_iff₀ np]
  linarith only [hx,mul_le_mul_of_nonneg_right ap ln]

theorem power_eq (n : ℕ) [NeZero n] (A L : ℝ) :
    (A * exp (2*L/n))^n = A^n * exp (2*L) := by
  rw [mul_pow,←Real.exp_nat_mul]
  congr 2
  have np : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem power (ap : 1/2 ≤ A) (ln : 0 ≤ L) (hx : (n:ℝ)*(‖x‖-A) ≤ L) :
    ‖x^n‖ ≤ A^n * exp (2*L) := by
  rw [norm_pow,←power_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (power_cap ap ln hx) n

theorem power_step {K : ℝ} (kp : 1/2 ≤ K) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (m : ℕ) :
    ‖x^m-y^m‖ ≤ K^m * (2*((m:ℝ)*‖x-y‖)) := by
  have kn : 0 ≤ K := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1)-y^(m+1) = x*(x^m-y^m) + (x-y)*y^m by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ]
    refine (add_le_add (mul_le_mul hx ih (norm_nonneg _) kn)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy m) (norm_nonneg _))).trans ?_
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right kp (show 0 ≤ ‖x-y‖*K^m by positivity)]

theorem power_diff (ap : 1/2 ≤ A) (ln : 0 ≤ L) (hx : (n:ℝ)*(‖x‖-A) ≤ L)
    (hy : (n:ℝ)*(‖y‖-A) ≤ L) (hxy : (n:ℝ)*‖x-y‖ ≤ X) :
    ‖x^n-y^n‖ ≤ A^n * exp (2*L) * (2*X) := by
  have an : 0 ≤ A := by linarith
  have k := ap.trans (le_mul_of_one_le_right an (one_le_exp (by positivity : 0 ≤ 2*L/n)))
  have v := power_step k (power_cap ap ln hx) (power_cap ap ln hy) n
  rw [power_eq] at v
  exact v.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hxy (by norm_num)) (by positivity))

end High
end HD44.Six.Counts.SparseRank.Pop
