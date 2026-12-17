import HD44.XHValid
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
open Mill Correction Osc.Cubic.Observed
variable {P : RowLaw p} {M k r b c d : ℝ}
variable [NeZero n] [NeZero p] {a : Fin p → ℂ}

def bill (M H L : ℝ) := 16 + 4*price M L + 16*H + 2*spread M H L

theorem bill_nn (mn : 0 ≤ M) (hp : 1 ≤ H) (lp : 1 ≤ L) : 0 ≤ bill M H L := by
  unfold bill
  linarith only [hp,price_one mn lp,spread_nn mn hp lp]

theorem pay (mn : 0 ≤ M) (hp : 1 ≤ H) (lp : 1 ≤ L) (kp : 1 ≤ k)
    (an : 0 ≤ A) {m : ℕ} (rp : 1 ≤ (m:ℝ)) :
    A^n*exp (4+2*(spread M H L*m)) * (3*(base M L k*k*m*eps n p)^4) /
      guard H ^ m ≤ A^n*exp (bill M H L*k+bill M H L*m)*goalRate n p := by
  let y := (m:ℝ)
  have pn := price_one mn lp
  have gn := zero_lt_one.trans_le hp
  have kn := zero_lt_one.trans_le kp
  have sn := spread_nn mn hp lp
  have yn := zero_lt_one.trans_le rp
  have en := eps_pos (n:=n) (p:=p)
  have f (x : ℝ) : x ≤ exp x := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have eq : A^n*exp (4+2*(spread M H L*m)) * (3*(base M L k*k*m*eps n p)^4) /
      guard H ^ m = A^n * (exp (4+2*(spread M H L*m))*(3*(price M L*exp (k/4)*k*m)^4)*(16*H)^m)
        * goalRate n p := by
    rw [←rate_eq,base,guard,inv_pow,div_inv_eq_mul,mul_pow]
    ring
  rw [eq]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) goal_pos.le
  have t := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (f 3)
    (pow_le_pow_left₀ (by have := zero_lt_one.trans_le pn; positivity)
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (f (price M L)) (exp_pos (k/4)).le)
        (f k) kn.le (by positivity)) (f y) yn.le (by positivity)) 4) (by positivity)
          (exp_pos _).le) (exp_pos (4+2*(spread M H L*m))).le)
      (pow_le_pow_left₀ (show 0 ≤ 16*H by positivity) (f (16*H)) m) (by positivity) (by positivity)
  refine t.trans ?_
  simp only [←Real.exp_add,←Real.exp_nat_mul]
  rw [Real.exp_le_exp]
  unfold bill y
  push_cast
  linarith only [hp,kp,rp,mul_le_mul_of_nonneg_right pn (show 0 ≤ k - 1 by linarith),
    mul_le_mul_of_nonneg_right pn yn.le,mul_nonneg gn.le kn.le,mul_nonneg sn kn.le]

end High
end HD44.Six.Counts.SparseRank.Pop
