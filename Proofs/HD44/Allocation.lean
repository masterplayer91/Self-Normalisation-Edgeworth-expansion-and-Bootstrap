import HD44.Products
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

/-- The deterministic bound applies to coefficients and to level differences.
An index may occur more than once, for example in different Gaussian blocks. -/
structure Envelope (p : ℕ) (B : ℝ) where
  count : ℕ
  term : Fin count → Term p
  coef : Fin count → ℝ
  nn : ∀ i, 0 ≤ coef i
  mass : ∑ i,coef i ≤ B

def allocate (t : Term p) (j : Fin p) :=
  ∑ k, if labels t k = j then (1:ℝ) else 0

theorem allocate_sum (t : Term p) (f : Fin p → ℝ) :
    ∑ j, allocate t j*f j = ∑ k, f (labels t k) := by
  simp only [allocate,sum_mul]
  rw [sum_comm];simp

def Envelope.weights (E : Envelope p B) (ω : Weights p C) : Weights p (C+4*B) where
  w j := ω.w j + ∑ i,E.coef i * allocate (E.term i) j
  nn j := add_nonneg (ω.nn j) (sum_nonneg fun i _ => mul_nonneg (E.nn i)
    (sum_nonneg fun _ _ => by split <;> norm_num))
  mass := by
    rw [sum_add_distrib,sum_comm (f:=fun (j : Fin p) i => E.coef i * allocate (E.term i) j)]
    apply add_le_add ω.mass
    have e (t : Term p) : ∑ j, allocate t j = 4 := by
      simpa using allocate_sum t (fun _ => 1)
    simp_rw [←mul_sum,e,←sum_mul]
    linarith only [E.mass]

theorem Envelope.enlarge (E : Envelope p B) (ω : Weights p C) (j : Fin p) :
    ω.w j ≤ (E.weights ω).w j :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (E.nn i)
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem Envelope.dom (E : Envelope p B) {ω : Weights p C} (d : dominates ω) :
    dominates (E.weights ω) := fun j => (d j).trans (E.enlarge ω j)

theorem price_id (ω : Weights p C) (x : Rows n p) :
    budget n 0 ω x = goalRate n p + ∑ j,ω.w j * columnCost x j := by
  simp [columnCost,budget,bill,column,paid]

theorem split_price (E : Envelope p B) (ω : Weights p C) (x : Rows n p) :
    budget n 0 (E.weights ω) x =
    budget n 0 ω x + ∑ i,E.coef i * ∑ k,columnCost x (labels (E.term i) k) := by
  rw [price_id,price_id]
  simp only [Envelope.weights,add_mul,sum_add_distrib,←add_assoc,add_right_inj]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←allocate_sum,mul_sum]
  apply sum_congr rfl;intro j _;ring

theorem envelope_mono (E : Envelope p B) (ω : Weights p C) (x : Rows n p) :
    budget n 0 ω x ≤ budget n 0 (E.weights ω) x := by
  rw [split_price]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (E.nn i) (sum_nonneg fun _ _ => cc_nn _ _))

theorem envelope_sq (E : Envelope p B) (ω : Weights p C) (e : Energy x) :
    ∑ i,E.coef i*(value x (E.term i))^2 ≤ 8*budget n 0 (E.weights ω) x := by
  have z := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (mixed_sq e (E.term i)) (E.nn i))
  rw [split_price]
  apply z.trans
  rw [mul_add,mul_sum (a:=8)]
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (budget_pos le_rfl _ _).le) ?_
  exact sum_le_sum fun i _ => le_of_eq (by ring)

end Correction
end HD44.Six
