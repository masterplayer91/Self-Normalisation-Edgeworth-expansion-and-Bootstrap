import HD44.ScatterIndex
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

variable {a : Tensor ι n} {b : Base ι} {S : Finset (Fin n)} {r t : ι → ℝ}
  {u v : Vec n} {z : Pick n} {i : Fin n}

set_option linter.unusedSectionVars false

def unitBase (B : ℝ) : Base ι := fun _ _ => B
def absA (a : Tensor ι n) : Tensor ι n := fun j l i => |a j l i|
def fee (a : Tensor ι n) (B : ℝ) (r : ι → ℝ) (j : Term ι n) :=
  |r j.1| * coef (absA a) (unitBase B) j * mono j.2 (fun _ => 4)

def supportBill (j : Term ι n) : Finset (Fin n) :=
  if 2 ≤ (supp j.2).card then supp j.2 else univ

def jointFee (a : Tensor ι n) (B : ℝ) (r : ι → ℝ) (j : Term ι n) :=
  if 2 ≤ (supp j.2).card then fee a B r j else 0

def bill1 (a : Tensor ι n) (B : ℝ) (r : ι → ℝ) (S : Finset (Fin n)) (j : Term ι n) :=
  fee a B r j * keep S j.2

theorem keep_nn (S : Finset (Fin n)) (z : Pick n) : 0 ≤ keep S z := by
  unfold keep; split <;> norm_num
theorem fee_nn (bp : 0 ≤ B) (a : Tensor ι n) (r : ι → ℝ) (j : Term ι n) :
    0 ≤ fee a B r j := by
  refine mul_nonneg (mul_nonneg (abs_nonneg _) (prod_nonneg ?_)) (prod_nonneg ?_)
  · intro l _
    cases j.2 l <;> simp [part,absA,unitBase,bp]
  · intro l _
    cases j.2 l <;> simp [sqAt]

theorem joint_nn (bp : 0 ≤ B) (a : Tensor ι n) (r : ι → ℝ) (j : Term ι n) :
    0 ≤ jointFee a B r j := by
  unfold jointFee; split
  · exact fee_nn bp a r j
  · exact le_rfl

theorem two_rows (ne : 2 ≤ n) (j : Term ι n) : 2 ≤ (supportBill j).card := by
  unfold supportBill; split
  · assumption
  · simpa

theorem fee_bound (base : ∀ j l, |b j l| ≤ B) (vv : ∀ i, |v i| ≤ 4)
    (a : Tensor ι n) (r : ι → ℝ) (j : Term ι n) :
    |r j.1 * coef a b j * keep S j.2 * mono j.2 v| ≤ bill1 a B r S j := by
  have hc : |coef a b j| ≤ coef (absA a) (unitBase B) j := by
    unfold coef; rw [Finset.abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro l _
    cases j.2 l <;> simp [part,unitBase,absA,base]
  have hm : |mono j.2 v| ≤ mono j.2 (fun _ => 4) := by
    unfold mono; rw [Finset.abs_prod]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro l _
    cases j.2 l with
    | none => simp [sqAt]
    | some i =>
      rw [sqAt,sqAt,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (vv i) 2
  unfold bill1 fee
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (keep_nn S j.2),mul_right_comm _ (keep S j.2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc
    (abs_nonneg _)) hm (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)))) (keep_nn _ _)

theorem bill_sum (bp : 0 ≤ B) (_dp : 0 ≤ D)
    (budget : ∀ j l, ∑ i ∈ S, |a j l i| ≤ D) (r : ι → ℝ) :
    ∑ j,bill1 a B r S j ≤ (∑ j, |r j|) * (B+16*D)^3 := by
  have eq : (∑ j,bill1 a B r S j) =
      poly (fun j => |r j|) (slots (absA a) (unitBase B) S (fun _ => 4)) := by
    rw [expand]
    apply sum_congr rfl; intro j _
    simp only [bill1,fee]
    ring
  rw [eq,poly,sum_mul]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have pos (l : Fin 3) : 0 ≤ slots (absA a) (unitBase B) S (fun _ => 4) j l := by
    unfold slots unitBase absA; positivity
  have est (l : Fin 3) : slots (absA a) (unitBase B) S (fun _ => 4) j l ≤ B+16*D := by
    unfold slots unitBase absA;rw [←sum_mul]
    linarith [budget j l]
  exact (prod_le_prod (fun l _ => pos l) (fun l _ => est l)).trans_eq (by simp)

theorem joint_sum (bp : 0 ≤ B) (dp : 0 ≤ D)
    (budget : ∀ j l, ∑ i, |a j l i| ≤ D) (t : ι → ℝ) :
    ∑ j,jointFee a B t j ≤ (∑ j, |t j|) * (B+16*D)^3 := by
  refine le_trans ?_ (bill_sum bp dp budget t)
  apply sum_le_sum
  intro j _
  simp only [jointFee,bill1,keep,subset_univ,if_true,mul_one]
  split
  · exact le_rfl
  · exact fee_nn bp a t j

theorem selected_sum (a : Tensor ι n) (B : ℝ) (t : ι → ℝ) (S : Finset (Fin n)) :
    Sel.cost supportBill (jointFee a B t) S =
      ∑ j, if 2 ≤ (supp j.2).card then bill1 a B t S j else 0 := by
  apply sum_congr rfl
  intro j _
  by_cases h : 2 ≤ (supp j.2).card <;> simp [h,Sel.cost,bill1,jointFee,supportBill,keep]

end Cubic
end Uniform
end HD44.Six
