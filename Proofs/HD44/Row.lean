import HD44.Budget
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

variable {P : RowLaw p}
def rowPrice (n : ℕ) (ω : Weights p C) (x : Vec p) :=
  widthScale n p * (1+∑ j,ω.w j * x j ^ 6)
theorem row_nn (ω : Weights p C) (x : Vec p) : 0 ≤ rowPrice n ω x :=
  mul_nonneg (by unfold widthScale;positivity)
    (add_nonneg zero_le_one (sum_nonneg fun j _ => mul_nonneg (ω.nn j) (by positivity)))

theorem row_sum [NeZero n] (ω : Weights p C) (x : Rows n p) :
    ∑ i, rowPrice n ω (x i) = budget n 0 ω x := by
  unfold rowPrice budget bill column paid
  simp only [zero_mul,exp_zero,sub_self,add_zero]
  rw [← mul_sum,sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun i j => ω.w j*x i j^6)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum]
  rw [mul_add,mul_comm _ (n:ℝ),cost_id,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem row_mean (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M)
    (ω : Weights p C) :
    Integrable (rowPrice n ω) (P:Measure (Vec p)) ∧
    ∫ x, rowPrice n ω x ∂(P:Measure (Vec p)) ≤ widthScale n p * (1+C*M) := by
  have h := fun (j : Fin p) (_ : j ∈ univ) => (mom.int6 j).const_mul (ω.w j)
  have hi := integrable_finset_sum univ h
  constructor
  · exact ((integrable_const (1:ℝ)).add hi).const_mul _
  unfold rowPrice
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_finset_sum _ h]
  simp only [integral_const,Measure.real, measure_univ, ENNReal.toReal_one,one_smul,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold widthScale; positivity)
  refine add_le_add le_rfl ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mom.mom6 i) (ω.nn i)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ω.mass mn

end HD44
