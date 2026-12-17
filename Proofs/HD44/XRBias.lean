import HD44.XRSum
import HD44.XRAtom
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


theorem comp_bias (n : ℕ) [NeZero n] (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    n * |∫ x, comp n j x ∂(P:Measure (Vec p))| ≤ M * goalRate n p := by
  have mp := mu_pos (n:=n) (p:=p)
  have cp := cut_pos (n:=n) (p:=p)
  have capb : mu n p * cutoff n p ≤ 1 := cap_le n p
  have dif (x : Vec p) : |comp n j x - mu n p * x j| ≤ widthScale n p*x j^6 := by
    unfold comp core
    split_ifs with h
    · rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos mp,←cut_scale,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
      have perr : mu n p * cutoff n p^6 ≤ |x j|^5 := by
        rw [show cutoff n p^6 = cutoff n p*cutoff n p^5 by ring,←mul_assoc]
        exact (mul_le_of_le_one_left (by positivity) capb).trans (pow_le_pow_left₀ cp.le h.le _)
      calc
        _ = mu n p * cutoff n p^6 * |x j| := by ring
        _ ≤ |x j|^5 * |x j| := mul_le_mul_of_nonneg_right perr (abs_nonneg _)
        _ = _ := by rw [←pow_succ,Even.pow_abs (by decide : Even 6)]
    · rw [sub_self,abs_zero];unfold widthScale;positivity
  have q := (abs_integral_le_integral_abs (μ:=(P:Measure (Vec p))) (f:=fun x => comp n j x - mu n p*x j)).trans
    (integral_mono ((comp_int P n j).sub ((lin_integrable mom j).const_mul _)).abs
      ((mom.int6 j).const_mul _) dif)
  rw [integral_sub (comp_int P n j) ((lin_integrable mom j).const_mul _),integral_const_mul,
    (std j).1,mul_zero,sub_zero,integral_const_mul] at q
  have e : (n:ℝ) * widthScale n p = goalRate n p := by
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    unfold widthScale goalRate
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left (mom.mom6 j)
    (by unfold widthScale; positivity))) (Nat.cast_nonneg n)).trans_eq ?_
  rw [←mul_assoc,e,mul_comm]

theorem raw_bias (n : ℕ) [NeZero n] (mn : 0 ≤ M) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (ha : ∑ i, ‖a i‖ ≤ H) :
    n * ‖∫ x, raw n a x ∂(P:Measure (Vec p))‖ ≤ H * M * goalRate n p := by
  have it (i : Fin p) (_ : i ∈ univ) := (comp_int P n i).ofReal.const_mul (a i)
  unfold raw
  erw [integral_finset_sum _ it]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_sum,mul_assoc H]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (mul_nonneg mn goal_pos.le))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  erw [integral_const_mul,integral_complex_ofReal,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (comp_bias n std mom i) (norm_nonneg _)

end HD44.Six.Counts.SparseRank.Pop
