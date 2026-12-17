import HD44.SlotCharge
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

abbrev Quad (p : ℕ) := Fin 4 → Slot p

def mono4 (P : RowLaw p) (x : Rows n p) (v : Quad p) :=
  |∏ u, Slot.increment P x (v u)|

def countLab (v : Quad p) (j : Fin p) : ℝ :=
  ∑ u, ∑ i,if (v u).lab i = j then (1:ℝ) else 0

theorem charge_labels (x : Rows n p) (v : Quad p) :
    (∑ u, (v u).cost x) = ∑ j,countLab v j * columnCost x j := by
  simp only [countLab,sum_mul,ite_mul,one_mul,zero_mul,Slot.cost]
  rw [sum_comm (f:=fun j u => ∑ i,if (v u).lab i = j then columnCost x j else 0)]
  apply sum_congr rfl; intro u _
  rw [sum_comm (f:=fun j i => if (v u).lab i = j then columnCost x j else 0)]
  simp

theorem mono_le (P : RowLaw p) (x : Rows n p) (v : Quad p) :
    mono4 P x v ≤ ∑ u,Slot.increment P x (v u)^4 := by
  unfold mono4
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simpa only [mul_assoc,add_assoc] using abs4 (Slot.increment P x (v 0))
    (Slot.increment P x (v 1)) (Slot.increment P x (v 2)) (Slot.increment P x (v 3))

structure Majorant (ω : Weights p C) (j : Fin p) (H : ℝ) where
  count : ℕ
  dir : Fin count → Quad p
  w : Fin count → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : (∑ i,w i) ≤ H
  incidence : ∀ k, (∑ i,w i * countLab (dir i) k) ≤
      H*(ω.w k + if k = j then 1 else 0)

variable {ω : Weights p C} {j : Fin p}

def bound4 (P : RowLaw p) (x : Rows n p) (U : Majorant ω j H) :=
  ∑ i,U.w i*mono4 P x (U.dir i)

theorem Majorant.pos (U : Majorant ω j H) : 0 ≤ H :=
  (sum_nonneg fun i _ => U.nn i).trans U.mass

theorem incidence_sum (U : Majorant ω j H) (x : Rows n p) :
    (∑ i,U.w i * ∑ u, (U.dir i u).cost x) ≤
      H*((∑ k,ω.w k*columnCost x k)+columnCost x j) := by
  have h := sum_le_sum (s:=univ) fun k _ =>
    mul_le_mul_of_nonneg_right (U.incidence k) (cc_nn x k)
  simp only [sum_mul,mul_assoc,add_mul,ite_mul,one_mul,zero_mul,←mul_sum,
    sum_add_distrib] at h
  simp_rw [charge_labels,mul_sum]
  rw [sum_comm]
  simpa only [mul_sum,Finset.sum_ite_eq',mem_univ,if_true,mul_ite,mul_zero] using h

end Correction
end HD44.Six
