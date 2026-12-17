import HD44.SignedSum
import HD44.EmpiricalJets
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

def depth (n : ℕ) := ⌈2*log n / log 2⌉₊ + 1

theorem rate_min : (1:ℝ)/(n:ℝ)^2 ≤ goalRate n p := by
  have h := size_lb (n:=n) (p:=p)
  exact div_le_div_of_nonneg_right (one_le_pow₀ h) (sq_nonneg _)

theorem depth_error : (1/2:ℝ)^depth n ≤ goalRate n p := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  have z : 2 * log n ≤ (depth n:ℝ) * log 2 := by
    rw [←div_le_iff₀ l,depth,Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (2*log n / log 2)]
  have u := exp_le_exp.mpr z
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),show (2:ℝ)=↑(2:ℕ) by norm_num,
    exp_nat_mul,exp_log pn] at u
  rw [div_pow,one_pow]
  exact (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)^2)
    (by simpa using u)).trans rate_min

theorem tiny_joint (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty) :
    exp (-((massCost T κ + 5) * ((I.card:ℝ)*Dsize n p))) ≤
      goalRate n p * joint (table F q) I := by
  let σ : I → Bool := fun _ => true
  let v := (I.card:ℝ)*Dsize n p
  let c := massCost T κ
  have pn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := size_lb (n:=n) (p:=p)
  have dv : Dsize n p ≤ v := le_mul_of_one_le_left (zero_le_one.trans dp)
    (by exact_mod_cast ne.card_pos)
  have nv := (pdim (n:=p) (p:=n))
  rw [show Dsize p n = Dsize n p by unfold Dsize;ring] at nv
  have z : (n:ℝ)^2 ≤ exp (2*v) := by
    rw [two_mul,exp_add,←sq]
    exact pow_le_pow_left₀ pn.le (nv.trans (exp_le_exp.mpr dv)) 2
  have w : 4 ≤ exp (3*v) := by linarith [add_one_le_exp (3*v)]
  have j := (mass_lower law.std law.spec kp fac loc _ (signVec_abs I σ)).trans
    (orthant_le F q I σ)
  refine le_trans ?_ (mul_le_mul rate_min j (by positivity) (goal_pos.le))
  change exp (-((c+5)*v)) ≤ 1 / (n:ℝ)^2 * (exp (-(c*v))/4)
  rw [div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul z w (by norm_num) (exp_pos _).le)
      (exp_pos _).le).trans_eq ?_
  rw [←exp_add,←exp_add];congr 1;ring

def factorCost (A : ℝ) (k : ℕ) := A^k
def expenses (F : Mat p) (q A : ℝ) :=
  OrdinaryWildThreeHalves.AdaptiveSieve.coeff (factorCost A) (cover (table F q) A)

theorem fc_nn (ap : 1 ≤ A) : ∀ k, 0 ≤ factorCost A k := fun k => pow_nonneg (by linarith) k
theorem fc_mono (ap : 1 ≤ A) : Monotone (factorCost A) := fun _ _ h => pow_le_pow_right₀ ap h

theorem expenses_nn (ap : 1 ≤ A) (F : Mat p) (q : ℝ) (j : Fin p) : 0 ≤ expenses F q A j :=
  coeff_nn (fc_nn ap) (cover_nn (table_nn F q) (by linarith : 0 ≤ A)) j

theorem total_expenses (kp : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 1 ≤ A) :
    ∑ j, expenses F q A j ≤ A * price K T (2*A*A) := by
  have an : 0 ≤ A := by linarith
  apply label_budget kp law fac loc le_rfl an (by positivity : 0 ≤ 2*A) an
  intro k
  rw [factorCost,pow_succ,mul_pow,←mul_assoc,mul_comm _ A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le) (pow_nonneg an _)) an

end Counts
end HD44.Six
