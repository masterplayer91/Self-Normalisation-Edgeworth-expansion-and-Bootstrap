import HD44.XModel
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


theorem rawWave_eq (P : RowLaw p) (θ d : Vec p) (X : Rows n p) :
    rawWave P n θ d X = Complex.exp (∑ i, raw n (numArg n θ d) (X i)) := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have ds : (√(Dsize n p):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr dp).ne'
  have sum_comp (j : Fin p) :
      ∑ i, comp n j (X i) = √(Dsize n p)*popLinear n p j X := by
    simp only [comp, ← mul_sum, mu, Real.sqrt_div dp.le,popLinear,trim]
    ring
  unfold rawWave raw
  congr 1
  rw [sum_comm]
  simp only [← mul_sum, ← Complex.ofReal_sum,sum_comp]
  simp only [Uniform.Cubic.pair,numArg,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  field_simp
  ring

end HD44.Six.Counts.SparseRank.Pop
