import HD44.BudgetTail
import HD44.Score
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

def ss (X : Fin n → E → ℝ) (x : Fin n → E) :=
  (total X x)^2/total (power X 2) x
theorem scaled_score {x : Fin n → E} {z : Rows n p} {j : Fin p}
    (nz : r ≠ 0) (eq : ∀ i, X i (x i) = r*z i j) :
    ss X x = component z j ^2 := by
  unfold ss total power component columnNorm
  simp_rw [eq,mul_pow,←mul_sum]
  rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 nz)]

theorem force {S V m R : ℝ} (mn : 0 ≤ m) (rn : 0 ≤ R)
    (q : s^2-R < V) (e : s^2-m < S^2/V) :
    s^2-R ≤ |S|+m := by
  by_contra! no
  have vp : 0 < V := by linarith [abs_nonneg S]
  have w := (lt_div_iff₀ vp).mp e
  have a : |S| < s^2 - m := by linarith
  have b : |S| < V := by linarith
  have k := mul_le_mul a.le b.le (abs_nonneg S) ((abs_nonneg _).trans a.le)
  rw [←sq,sq_abs] at k
  linarith

include h
theorem alarm_of_shift {x x' : Fin n → E}
    (mn : 0 ≤ a) (un : 0 ≤ total U x')
    (e : s^2 - (a+total U x') < ss X x')
    (qd : total (power X 2) x ≤ total (power X 2) x' + C^2)
    (sd : |total X x'| ≤ |total X x|+C)
    (md : total U x' ≤ total U x+1) : x ∈ alarm X U D s C a := by
  have cp := h.big
  have dp := h.Dp
  unfold alarm
  apply or_iff_not_imp_left.mpr
  intro hx
  change ¬ -D*(s^2-(2*C+1)) ≤ ∑ i,-D*X i (x i)^2 at hx
  rw [←mul_sum,not_le] at hx
  have q : s^2-(2*C+1) < total (power X 2) x :=
    by
      by_contra! ne
      exact (not_le_of_gt hx) (mul_le_mul_of_nonpos_left ne (by linarith))
  have z := force (add_nonneg mn un) (show 0 ≤ 2*C+1+C^2 by nlinarith)
    (show s^2-(2*C+1+C^2) < total (power X 2) x' by linarith) e
  have l : s^2-(5*C+1+C^2+a) ≤ |total X x|+total U x := by linarith
  have eq (σ) : total (linear σ X U) x = σ*total X x + total U x := by
    simp only [total,linear,sum_add_distrib,←mul_sum]
  rcases le_total 0 (total X x) with v|v
  · left;change _ ≤ total _ x
    rw [eq,one_mul]; rwa [abs_of_nonneg v] at l
  right;change _ ≤ total _ x
  rw [eq,neg_one_mul]; rwa [abs_of_nonpos v] at l

theorem alarm_plain {x : Fin n → E} (mn : 0 ≤ a)
    (e : s^2-a < ss X x) : x ∈ alarm X U D s C a := by
  have c := h.big
  have u : 0 ≤ total U x := sum_nonneg fun i _ => by
    rcases h.bit i (x i) with v|⟨v,_⟩ <;> simp [v]
  exact alarm_of_shift h mn u (by linarith) (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (by linarith)) (by linarith)

theorem alarm_reset (i : Fin n) (x : Fin n → E) (y : E)
    (ym : U i y = 1)
    (e : s^2-total U (setAt i x y) < ss X (setAt i x y)) :
    x ∈ alarm X U D s C 0 := by
  have c := h.big
  have u : 0 ≤ total U (setAt i x y) := sum_nonneg fun j _ => by
    rcases h.bit j (setAt i x y j) with v|⟨v,_⟩ <;> simp [v]
  have z : X i y = 0 := ((h.bit i y).resolve_left (by linarith)).2
  have ne : 0 ≤ U i (x i) := by
    rcases h.bit i (x i) with v|⟨v,_⟩ <;>simp [v]
  have r (Y : Fin n → E → ℝ) : total Y (setAt i x y) = rest Y i x + Y i y := by
    rw [sum_rest Y i,rest_fix];simp [setAt]
  apply alarm_of_shift h le_rfl u (by simpa)
  · rw [r,sum_rest (power X 2) i]
    unfold power;rw [z,zero_pow (by decide : 2 ≠ 0),add_zero]
    have k := pow_le_pow_left₀ (abs_nonneg _) (h.max i (x i)) 2
    rw [sq_abs] at k
    linarith
  · rw [r,z,add_zero,sum_rest X i]
    refine (le_of_eq ?_).trans ((abs_sub _ _).trans (add_le_add le_rfl (h.max i (x i))))
    rw [add_sub_cancel_right]
  rw [r,ym,sum_rest U i];linarith
end Mill

end HD44.Six
