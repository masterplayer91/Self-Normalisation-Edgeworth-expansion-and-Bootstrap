import HD44.LocalRate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

open Correction
variable {V : ℝ} {e : Fin p → ℝ}

def losses (V : ℝ) (e : Fin p → ℝ) (j : Fin p) := V + e j
def incidencePrice (A K T : ℝ) := A * price K T (2*A*A)
def combined (A K T : ℝ) := price K T (2*A) + 8*(incidencePrice A K T + 1)

def localError (n : ℕ) (F : Mat p) (q A T κ V : ℝ) (e : Fin p → ℝ) (I : Finset (Fin p)) :=
  A^(2*I.card) * (V + ∑ j ∈ I,e j) * joint (table F q) I +
    exp (-((massCost T κ + 5) * ((I.card:ℝ)*Dsize n p)))

theorem local_charge (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j) (ne : I.Nonempty) :
    localError n F q A T κ V e I ≤
    toll (factorCost A) (losses V e) (cover (table F q) A) I := by
  have an : 1 ≤ A := by linarith
  have v := goal_pos.le.trans rv
  have g := joint_nn (table_nn F q) I
  have d : V + ∑ j ∈ I,e j ≤ ∑ j ∈ I,losses V e j := by
    simp only [losses,sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (le_mul_of_one_le_left v (by exact_mod_cast ne.card_pos)) le_rfl
  have y : goalRate n p ≤ A^(2*I.card)*(V + ∑ j ∈ I,e j) :=
    (rv.trans (le_add_of_nonneg_right (sum_nonneg (fun i _ => en i)))).trans
      (le_mul_of_one_le_left (add_nonneg v (sum_nonneg fun i _ => en i)) (one_le_pow₀ an))
  have c := (tiny_joint kp law fac loc ne).trans (mul_le_mul_of_nonneg_right y g)
  have an' : 0 ≤ A := by linarith
  unfold localError
  refine (add_le_add le_rfl c).trans ?_
  rw [←two_mul,←mul_assoc,←mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ap (pow_nonneg an' _))
    (add_nonneg v (sum_nonneg fun j _ => en j))) le_rfl g
    (by have := sum_nonneg (s:=I) (fun i _ => en i);positivity)).trans ?_
  unfold toll factorCost cover
  rw [two_mul,pow_add,pow_succ]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity :
    0 ≤ A * (A^I.card * A^I.card))) g) ?_
  exact le_of_eq (by ring)

theorem total_charge (kp : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (rv : goalRate n p ≤ V)
    (sum : ∑ j, expenses F q A j * e j ≤ V) :
    (1/2:ℝ)^depth n * generating (table F q) (2*A) +
      8 * ∑ j, expenses F q A j * losses V e j ≤ combined A K T * V := by
  have v := goal_pos.le.trans rv
  have z := generating_bound kp law fac loc le_rfl (by linarith : 0 ≤ 2*A)
  have b := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (1/2:ℝ)^depth n)
  have y := mul_le_mul_of_nonneg_right (depth_error.trans rv) (show 0 ≤ price K T (2*A) from (exp_pos _).le)
  have w := mul_le_mul_of_nonneg_right (total_expenses kp law fac loc (by linarith : 1 ≤ A)) v
  simp only [losses,mul_add,sum_add_distrib,←sum_mul,combined,incidencePrice]
  linarith only [b,y,w,sum]

theorem column_nonneg (x : Rows n p) (j : Fin p) : 0 ≤ columnCost x j := by
  unfold columnCost widthScale;positivity

theorem fitted_charge (E : Envelope p B) (ω : Weights p C) (x : Rows n p)
    (dom : ∀ j, expenses F q A j ≤ ω.w j) (ap : 2 ≤ A) :
    goalRate n p ≤ budget n 0 (E.weights ω) x ∧
    ∑ j, expenses F q A j * columnCost x j ≤ budget n 0 (E.weights ω) x := by
  rw [price_id]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg ((E.weights ω).nn i) (column_nonneg _ _)),?_⟩
  exact le_add_of_nonneg_of_le goal_pos.le (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right ((dom j).trans (E.enlarge ω j)) (column_nonneg _ _))

end Counts
end HD44.Six
