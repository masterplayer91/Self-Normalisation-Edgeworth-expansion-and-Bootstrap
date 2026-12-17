import HD44.Moments
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}

theorem fourth_sq (e : Energy x) (j k l m : Fin p) :
    Dsize n p ^ 2 * v4 x j k l m ^ 2 ≤
       2 * (columnCost x k + columnCost x l + columnCost x m) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (z x j)
    (fun i => z x k i*z x l i*z x m i)
  have u := h.trans (mul_le_mul_of_nonneg_right (e j)
    (sum_nonneg fun i _ => sq_nonneg _))
  unfold v4
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (Dsize n p)),three_six x k l m]

theorem third_pow (e : Energy x) (j k l : Fin p) :
    v3 x j k l ^ 4 ≤ 8*(columnCost x k+2*columnCost x l) := by
  have h := (sum_mul_sq_le_sq_mul_sq univ (z x j) (fun i => z x k i*z x l i)).trans
    (mul_le_mul_of_nonneg_right (e j) (sum_nonneg fun i _ => sq_nonneg _))
  have f : (∑ i,(z x k i*z x l i)^2) = v4 x k k l l := by
    apply sum_congr rfl;intro i _;ring
  rw [f] at h
  have r := pow_le_pow_left₀ (sq_nonneg _) h 2
  change (v3 x j k l ^ 2)^2 ≤ _ at r
  linarith only [r,fourth_sq e k k l l]

/-- Tensor entries in the fourth-order and paired third-order contractions. -/
inductive Term (p : ℕ)
  | single (a b c d : Fin p)
  | paired (a b c d e f : Fin p)

def value (x : Rows n p) : Term p → ℝ
  | .single a b c d => v4 x a b c d
  | .paired a b c d e f => v3 x a b c * v3 x d e f

def labels : Term p → Fin 4 → Fin p
  | .single a b c d => ![a,b,c,d]
  | .paired _ b c _ e f => ![b,c,e,f]

def isSingle : Term p → Bool
  | .single .. => true
  | .paired .. => false

theorem mixed_sq (e : Energy x) (t : Term p) :
    value x t ^ 2 ≤ 8 * ∑ i, columnCost x (labels t i) := by
  cases t with
  | single a b c d =>
    simp [value,labels,Fin.sum_univ_succ]
    have h := (le_mul_of_one_le_left (sq_nonneg (v4 x a b c d))
      (one_le_pow₀ (n:=2) size_lb)).trans (fourth_sq e a b c d)
    linarith only [h,cc_nn x a,cc_nn x b,cc_nn x c,cc_nn x d]
  | paired a b c d u f =>
    simp [value,labels,Fin.sum_univ_succ]
    nlinarith only [third_pow e a b c,third_pow e d u f,
      sq_nonneg (v3 x a b c^2-v3 x d u f^2),cc_nn x b,cc_nn x u]

end Correction
end HD44.Six
