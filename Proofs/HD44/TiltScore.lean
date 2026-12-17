import HD44.Factor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

def drift (Q : Fin n → ProbabilityMeasure E) (Y : Fin n → E → ℝ) (i : Fin n) :=
  center (Q i : Measure E) (Y i)
def restY (Q : Fin n → ProbabilityMeasure E) (Y : Fin n → E → ℝ) (i : Fin n) (w : E) :=
  Y i w - drift Q Y i

theorem bdY (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i)) (i) :
    BD (restY Q Y i) := (m i).sub (BD.const _)
theorem sum_center (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (mg : BD g) :
    (∫ x,exp (total Y x)*total (restY Q Y) x*g x ∂indRows Q) =
      ∑ i, ∫ x, exp (total Y x)*restY Q Y i (x i)*g x ∂indRows Q := by
  have e (x) : exp (total Y x)*total (restY Q Y) x*g x =
      ∑ i,exp (total Y x)*restY Q Y i (x i)*g x := by
    rw [←sum_mul,←mul_sum];rfl
  simp_rw [e]
  exact integral_finset_sum _ fun i _ => (((bd_total m).ex.mul
    ((bdY Q m i).comp (measurable_pi_apply i))).mul mg).int _

theorem row_upper (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (hb : ∀ j x,|Y j x| ≤ B) (i : Fin n) :
    (∫ x,exp (total Y x)*restY Q Y i (x i)*total (restY Q Y) x ∂indRows Q) ≤
    exp (2*B)*(∫ z,Y i z^2 ∂(Q i : Measure E))*Z (indRows Q) (total Y) := by
  let U := restY Q Y
  let X := fun x : Fin n → E => Y i (x i)
  let V := fun x : Fin n → E => U i (x i)
  let d := drift Q Y i
  let g := fun x => rest U i x - d
  have r (x) : total U x = g x + X x := by
    rw [sum_rest U i];unfold g X; change _ + (Y i (x i) - d) = _;ring
  have em := (bd_total m).ex
  have xm : BD X := (m i).comp (measurable_pi_apply i)
  have vm : BD V := (bdY Q m i).comp (measurable_pi_apply i)
  have gm : BD g := (bd_rest (bdY Q m) i).sub (BD.const d)
  have cancel : (∫ x,exp (total Y x)*V x*g x ∂indRows Q) = 0 :=
    remove_center Q m hb i gm (by intro x y; unfold g; rw [rest_fix])
  have cancel' : (∫ x,exp (total Y x)*V x*d ∂indRows Q) = 0 :=
    remove_center Q m hb i (BD.const d) (by intros;rfl)
  have e (x) : exp (total Y x)*V x*total U x =
      exp (total Y x)*V x*g x + exp (total Y x)*V x*X x := by rw [r,mul_add]
  change (∫ x,exp (total Y x)*V x*total U x ∂indRows Q) ≤ _
  simp_rw [e]
  rw [integral_add (((em.mul vm).mul gm).int _) (((em.mul vm).mul xm).int _),cancel,zero_add]
  have low : 0 ≤ (∫ x,exp (total Y x)*X x^2 ∂indRows Q) -
      ∫ x,exp (total Y x)*V x*X x ∂indRows Q := by
    rw [←integral_sub ((em.mul xm.sq).int _) (((em.mul vm).mul xm).int _)]
    rw [←cancel']
    apply integral_mono (((em.mul vm).mul (BD.const d)).int _)
      (((em.mul xm.sq).sub ((em.mul vm).mul xm)).int _)
    intro x
    change exp (total Y x)*V x*d ≤ exp (total Y x)*X x^2 - exp (total Y x)*V x*X x
    have v : V x = X x - d := rfl
    rw [v]
    nlinarith only [mul_nonneg (exp_nonneg (total Y x)) (sq_nonneg d)]
  apply (sub_nonneg.mp low).trans
  have a : (∫ x, exp (total Y x)*X x^2 ∂indRows Q) ≤
      exp B * ((∫ z,Y i z^2 ∂(Q i:Measure E)) * Z (indRows Q) (rest Y i)) := by
    unfold Z
    rw [←extract Q i (m i).sq (bd_rest m i).ex (by intro x y;rw [rest_fix]),←integral_const_mul]
    apply integral_mono ((em.mul xm.sq).int _)
      ((((xm.sq).mul (bd_rest m i).ex).int _).const_mul _)
    intro x
    change exp (total Y x)*X x^2 ≤ exp B*(X x^2*exp (rest Y i x))
    rw [sum_rest Y i,exp_add]
    have h := exp_le_exp.mpr (le_trans (le_abs_self _) (hb i (x i)))
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X x^2*exp (rest Y i x))]
  have b : Z (indRows Q) (rest Y i) ≤ exp B * Z (indRows Q) (total Y) := by
    unfold Z
    rw [←integral_const_mul]
    refine integral_mono ((bd_rest m i).ex.int _) ((em.int _).const_mul _) ?_
    intro x
    dsimp only
    rw [←exp_add,exp_le_exp,sum_rest Y i]
    linarith [(abs_le.mp (hb i (x i))).1]
  have z : 0 ≤ (∫ z,Y i z^2 ∂(Q i:Measure E)) := integral_nonneg fun _ => sq_nonneg _
  refine a.trans ?_
  rw [two_mul,exp_add]
  convert mul_le_mul_of_nonneg_left b (mul_nonneg (exp_nonneg B) z) using 1 <;> ring
end Mill

end HD44.Six
