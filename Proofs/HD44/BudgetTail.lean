import HD44.ArrayExp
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

variable {D σ : ℝ} {X U : Fin n → E → ℝ}
variable (h : ArrayBound Q X U D s C)

def heavy (C : ℝ) := C+C^2
def millsPrice (C J : ℝ) :=
  1 + 2*tailCost C (inflate C)*J*exp (5*C+1+C^2) +
  J*(2*heavy C+1)*exp (heavy C)
def alarm (X U : Fin n → E → ℝ) (D s C m : ℝ) :=
  tail (fun i z => -D*X i z^2) (-D*(s^2-(2*C+1))) ∪
  (tail (linear 1 X U) (s^2-(5*C+1+C^2+m)) ∪
   tail (linear (-1) X U) (s^2-(5*C+1+C^2+m)))

theorem mills_pos (cp : 0 ≤ C) (jp : 0 ≤ J) : 0 < millsPrice C J := by
  unfold millsPrice tailCost heavy;positivity

include h
theorem lin_tail (sig : |σ| = 1) (sp : 0 < s) (big : 2*heavy C ≤ s^2) (m : ℝ) :
    (indRows Q).real (tail (linear σ X U) (s^2-(5*C+1+C^2+m))) ≤
      tailCost C (inflate C)*(exp (-(s^2)/2)/s)*exp (5*C+1+C^2+m) := by
  unfold heavy at big
  apply tails Q (bd_linear h σ) (cap_linear h sig) sp _ _ (lin_sum h sig)
  · intro d
    exact le_trans (by linarith) (var_shift h sig d)
  change moment Q (linear σ X U) 2 ≤ _
  rw [linear_second h sig]
  linarith only [big,(abs_le.mp h.second).2,small_mean h,sq_nonneg C]

theorem risk (sp : 0 < s) (jp : 0 ≤ J) (dim : (p:ℝ) ≤ exp D)
    (price : p*(exp (-(s^2)/2)/s) ≤ J) (mn : 0 ≤ a) :
    p*(indRows Q).real (alarm X U D s C a) ≤ millsPrice C J * exp a := by
  have pn : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have cp := zero_le_one.trans h.big
  have cn : 0 ≤ tailCost C (inflate C) := by unfold tailCost; positivity
  have hp : 0 ≤ heavy C := by unfold heavy;positivity
  by_cases b : 2*heavy C ≤ s^2
  · have den := exponential_tail Q (fun i => (BD.const (-D)).mul (h.bx i).sq)
      (lower_sum h) (-D*(s^2-(2*C+1)))
    rw [show -D*s^2+2*C*D - -D*(s^2-(2*C+1)) = -D by ring] at den
    have low := (mul_le_mul dim den measureReal_nonneg (exp_nonneg D)).trans_eq
      (by rw [←exp_add,add_neg_cancel,exp_zero] : exp D * exp (-D) = 1)
    have z (j : ℝ) (e : |j|=1) := (mul_le_mul_of_nonneg_left (lin_tail h e sp b a) pn).trans
      (le_of_eq (by ring : (p:ℝ)*(tailCost C (inflate C)*(exp (-(s^2)/2)/s)*exp (5*C+1+C^2+a)) =
        tailCost C (inflate C)*(p*(exp (-(s^2)/2)/s))*exp (5*C+1+C^2+a)))
    have upper (j : ℝ) (e : |j|=1) := (z j e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left price cn) (exp_nonneg _))
    unfold alarm
    refine (mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _))) pn).trans ?_
    rw [mul_add,mul_add]
    refine (add_le_add low (add_le_add (upper 1 abs_one)
      (upper (-1) (by norm_num)))).trans ?_
    rw [exp_add _ a]
    unfold millsPrice
    linarith only [one_le_exp mn,
      show 0 ≤ J*(2*heavy C+1)*exp (heavy C)*exp a by positivity]
  · have e : s ≤ 2*heavy C+1 := by nlinarith [sq_nonneg (s-1)]
    have pe : p ≤ J * s * exp (s^2/2) := by
      rw [←mul_div_assoc, div_le_iff₀ sp,neg_div,exp_neg,←div_eq_mul_inv,
        div_le_iff₀ (exp_pos _)] at price
      exact price
    have w := pe.trans (mul_le_mul (mul_le_mul_of_nonneg_left e jp)
      (exp_le_exp.mpr (show s^2/2 ≤ heavy C by linarith)) (exp_nonneg _) (by positivity))
    apply (mul_le_of_le_one_right pn measureReal_le_one).trans
    apply w.trans
    apply le_trans _ (le_mul_of_one_le_right (mills_pos cp jp).le (one_le_exp mn))
    unfold millsPrice
    exact le_add_of_nonneg_left (by positivity)

theorem alarm_meas (m : ℝ) : MeasurableSet (alarm X U D s C m) := by
  have t (Y : Fin n → E → ℝ) (hm : ∀ i,BD (Y i)) (a : ℝ) :
      MeasurableSet (tail Y a) := measurableSet_le measurable_const (bd_total hm).m
  exact (t _ (fun i => (BD.const (-D)).mul (h.bx i).sq) _).union
    ((t _ (bd_linear h 1) _).union (t _ (bd_linear h (-1)) _))
end Mill

end HD44.Six
