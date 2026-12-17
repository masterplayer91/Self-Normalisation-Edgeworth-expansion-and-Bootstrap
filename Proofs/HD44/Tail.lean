import HD44.Scales
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p]

def tails (x : Rows n p) (j : Fin p) :=
  univ.filter (fun i => Hcore n p < |x i j| ∧ |x i j| ≤ cutoff n p)
def bigSquares (x : Rows n p) (j : Fin p) :=
  ∑ i ∈ tails x j, mu n p^2 * (x i j)^2
def columnCost (x : Rows n p) (j : Fin p) :=
  widthScale n p * ∑ i,x i j^6

theorem card_tail (x : Rows n p) (j : Fin p) :
    ((tails x j).card:ℝ) ≤ number (Hcore n p) j x := by
  have r : ∀ i ∈ tails x j, marked (Hcore n p) j (x i) = 1 := by
    intro i hi; exact if_pos (mem_filter.mp hi).2.1
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => marked (Hcore n p) j (x i))
    (subset_univ (tails x j)) (fun _ _ _ => mark_nn _ _)
  rw [sum_congr rfl r,sum_const,nsmul_eq_mul,mul_one] at h;exact h

theorem tail_max (x : Rows n p) (j : Fin p) :
    Dsize n p * bigSquares x j ≤ number (Hcore n p) j x := by
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have h (i) (hi : i ∈ tails x j) :
      Dsize n p * (mu n p^2 * x i j ^2) ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hi).2.2 2
    rw [sq_abs] at h
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg (mu n p))) d.le).trans
    unfold cutoff mu
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    rw [div_le_iff₀ (by positivity : 0 < Dsize n p ^ 2),one_mul,sq]
  unfold bigSquares
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  simpa using card_tail x j

theorem tail_cube (x : Rows n p) (j : Fin p) :
    (Dsize n p)^3 * bigSquares x j ^ 3 ≤
      number (Hcore n p) j x ^ 2 * columnCost x j := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have id : Dsize n p^3 * mu n p ^6 = widthScale n p := by
    unfold widthScale mu
    rw [show (6:ℕ) = 2*3 from rfl,pow_mul (√(Dsize n p/(n:ℝ))),
       Real.sq_sqrt (by positivity)]
    ring
  have q := tail_cubic (tails x j) (fun i => x i j) (mu n p)
  apply (mul_le_mul_of_nonneg_left q (pow_nonneg d.le 3)).trans
  have e := sum_le_sum_of_subset_of_nonneg (f:=fun i => x i j ^6)
    (subset_univ (tails x j)) (fun _ _ _ => by positivity)
  unfold columnCost
  rw [←id]
  convert mul_le_mul (pow_le_pow_left₀ (by positivity) (card_tail x j) 2)
    (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ Dsize n p^3 * mu n p^6))
    (by positivity) (sq_nonneg _) using 1
  ring

theorem tail_bounds {x : Rows n p}
    (reg : regular P (Hcore n p) (mu n p) (logInv n p) (coreBound n p M) x)
    (rs : goalRate n p < 1) (j : Fin p) :
    logInv n p * bigSquares x j ≤ 4+2*M ∧
    (Dsize n p * logInv n p^2)*bigSquares x j ^3 ≤ (4+2*M)^2 * columnCost x j := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have l := log_pos rs
  have v := reg.1 j
  unfold coreBound at v
  constructor
  · apply le_of_mul_le_mul_left _ d
    linarith only [v,mul_le_mul_of_nonneg_left (tail_max x j) l.le]
  have q := pow_le_pow_left₀ (mul_nonneg l.le (num_nn j x)) v 2
  have nn : 0 ≤ columnCost x j := by unfold columnCost widthScale; positivity
  apply le_of_mul_le_mul_left _ (pow_pos d 2)
  linarith only [mul_le_mul_of_nonneg_right q nn,
    mul_le_mul_of_nonneg_left (tail_cube x j) (sq_nonneg (logInv n p))]

end HD44.Six
