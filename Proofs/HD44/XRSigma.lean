import HD44.XRSum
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


open TrialPoly (Coord covar)

def quadSigma (P : RowLaw p) (n : ℕ) (a : Fin p → ℂ) :=
  (mu n p : ℂ)^2/2 * ∑ i, ∑ j, a i*a j*(correl P i j : ℂ)

def markSigma (P : RowLaw p) (n : ℕ) (b : Slot p → ℂ) :=
  (mu n p : ℂ)^2 * ∑ j : Coord p, b (covar j)*(correl P j.1 j.2 : ℂ)

def sigmaErr (P : RowLaw p) (n : ℕ) (c : Coord p → ℂ) :=
  ∑ j, c j * ((∫ x, (rawSlot n (covar j) x:ℂ) ∂(P:Measure (Vec p))) -
    (mu n p : ℂ)^2 * (correl P j.1 j.2 : ℂ))

theorem sigmaErr_bound (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    {c : Coord p → ℂ} (hc : ∑ j, ‖c j‖ ≤ C) :
    n * ‖sigmaErr P n c‖ ≤ C * (goalRate n p * (4*M)) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg goal_pos.le (by positivity)))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [norm_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [integral_complex_ofReal,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,←abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ←abs_mul]
  have h := cov_delta (n:=n) mn mom j.1 j.2
  rw [delta_center,offset] at h
  rw [show (n:ℝ) * ((∫ x, rawSlot n (covar j) x ∂(P:Measure (Vec p))) -
      mu n p^2 * correl P j.1 j.2) = -(mu n p^2)*(n*correl P j.1 j.2) +
      n * (∫ x, rawSlot n (covar j) x ∂(P:Measure (Vec p))) by ring]
  exact h

theorem quadSigma_eq (P : RowLaw p) (n : ℕ) [NeZero n] (a : Fin p → ℂ) :
    (∫ x, raw n a x^2/2 ∂(P:Measure (Vec p))) - quadSigma P n a =
      sigmaErr P n (fun j => a j.1*a j.2/2) := by
  have eq (x : Vec p) : raw n a x^2/2 =
      ∑ j : Coord p, a j.1*a j.2/2*(rawSlot n (covar j) x:ℂ) := by
    rw [raw,sq,sum_mul,sum_div,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro j _
    simp only [covar,rawSlot,Complex.ofReal_mul]
    ring
  simp_rw [eq]
  rw [integral_finset_sum,quadSigma,←Fintype.sum_prod_type (f:=fun j : Coord p =>
    a j.1*a j.2*(correl P j.1 j.2 : ℂ)),mul_sum,←sum_sub_distrib]
  · apply sum_congr rfl
    intro j _
    rw [integral_const_mul]
    ring
  · exact fun j _ => (rawSlot_int P n (covar j)).ofReal.const_mul _

theorem markSigma_eq (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) :
    (∫ x, rawMark n b 2 x ∂(P:Measure (Vec p))) - markSigma P n b =
      sigmaErr P n (fun j => b (covar j)) := by
  have eq (x : Vec p) : rawMark n b 2 x =
      ∑ j : Coord p, b (covar j) * (rawSlot n (covar j) x:ℂ) := by
    rw [rawMark,←Equiv.sum_comp (encode (p:=p)).symm]
    simp only [SlotCode,Fintype.sum_sum_type,encode,Equiv.coe_fn_symm_mk,degree,
      show (3:ℕ) ≠ 2 by decide, show (4:ℕ) ≠ 2 by decide, if_false, if_true,sum_const_zero,add_zero]
    rfl
  simp_rw [eq]
  rw [integral_finset_sum,markSigma,mul_sum,←sum_sub_distrib]
  · apply sum_congr rfl
    intro j _
    rw [integral_const_mul]
    ring
  · exact fun j _ => (rawSlot_int P n (covar j)).ofReal.const_mul _

end HD44.Six.Counts.SparseRank.Pop
