import HD44.Allocation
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

variable {E : Envelope p B}

def total (E : Envelope p B) (x : Rows n p) := ∑ i,E.coef i * |value x (E.term i)|

theorem total_bound (E : Envelope p B) (ω : Weights p C) (e : Energy x) :
    total E x ≤ √(8*B) * √(budget n 0 (E.weights ω) x) := by
  have cn := E.mass
  have bn := (sum_nonneg (s:=univ) fun i _ => E.nn i).trans cn
  have q := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r:=fun i => E.coef i * |value x (E.term i)|)
    (f:=E.coef) (g:=fun i => E.coef i * value x (E.term i)^2)
    (fun i _ => E.nn i) (fun i _ => mul_nonneg (E.nn i) (sq_nonneg _))
    (fun i _ => by rw [mul_pow,sq_abs];ring)
  have h := q.trans (mul_le_mul cn (envelope_sq E ω e)
    (sum_nonneg fun i _ => mul_nonneg (E.nn i) (sq_nonneg _)) bn)
  have dp := budget_pos (n:=n) (K:=0) le_rfl (E.weights ω) x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt dp.le]
  unfold total; linarith only [h]

abbrev Table (E : Envelope p B) (n : ℕ) := Rows n p → ℝ → Fin E.count → ℝ

def contraction (E : Envelope p B) (F : Table E n) (r : ℝ) (x : Rows n p) (u : ℝ) :=
  ∑ i, (if isSingle (E.term i) then r else 1) * F x u i * value x (E.term i)

def h (E : Envelope p B) (F : Table E n) := contraction E F 1
def g (E : Envelope p B) (F : Table E n) (x : Rows n p) (u : ℝ) :=
  ∑ i, (if isSingle (E.term i) then F x u i else 0) * value x (E.term i)

/-- Only the fourth-order summands carry the multiplier fourth moment. -/
theorem affine (E : Envelope p B) (F : Table E n) (x : Rows n p)
    (ν : ProbabilityMeasure ℝ) :
    corrected ν (h E F x) (g E F x) = contraction E F (Wild45.raw ν 4) x := by
  funext u
  unfold corrected h contraction g
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases q : isSingle (E.term i) <;> simp <;> ring

def Controlled (E : Envelope p B) (F : Table E n) (x : Rows n p) (η a : ℝ) :=
  (∀ i, |F x a i| ≤ E.coef i) ∧
  (∀ t, |t-a| ≤ η/2 → ∀ i, |F x t i-F x a i| ≤ E.coef i*|t-a|)

theorem point (E : Envelope p B) (F : Table E n) (hF : Controlled E F x η a)
    (ru : |r| ≤ 5) :
    |contraction E F r x a| ≤ 5*total E x := by
  unfold contraction total
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by split;exact ru;norm_num)
    (hF.1 i) (abs_nonneg _) (by norm_num)) (abs_nonneg _)

theorem change_level (E : Envelope p B) (F : Table E n) (hF : Controlled E F x η a)
    (ru : |r| ≤ 5) (ta : |t-a| ≤ η/2) :
    |contraction E F r x t-contraction E F r x a| ≤ 5*total E x*|t-a| := by
  unfold contraction total
  rw [←sum_sub_distrib,mul_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  have q : |if isSingle (E.term i) then r else 1| ≤ 5 := by split;exact ru;norm_num
  exact (mul_le_mul_of_nonneg_right (mul_le_mul q (hF.2 t ta i)
    (abs_nonneg _) (by norm_num)) (abs_nonneg _)).trans_eq (by ring)

end Correction
end HD44.Six
