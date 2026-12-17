import HD44.DiagonalDelta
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

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

variable {V : ℝ} {ω : Weights p C} {e : Fin p → ℝ} {f : Sheet p}

/-- Local size test. It has no sums across distinct intersections. -/
def LocalSize (n : ℕ) (F : Mat p) (q A V : ℝ) (e : Fin p → ℝ) (f : Sheet p) :=
  ∀ I, I.Nonempty → I.card ≤ order n p →
    |f I| ≤ toll (factorCost A) (fun j => √V + √(e j)) (cover (table F q) A) I

theorem ledger (ap : 1 ≤ A) (vp : 0 < V) (en : ∀ j, 0 ≤ e j)
    (pay : ∑ j, ω.w j * e j ≤ V) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (emp : f ∅ = 0) (h : LocalSize n F q A V e f) :
    |tally n f| ≤ (2*C+1)*√V := by
  have an := zero_le_one.trans ap
  have dn (j : Fin p) : 0 ≤ √V + √(e j) := by positivity
  have fn : ∀ k, 0 ≤ factorCost A k := fun k => pow_nonneg an k
  have gn := cover_nn (table_nn F q) an
  have pr := all_tolls fn dn gn univ (order n p)
  unfold tally partialSum
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (pr.trans ?_))
  · apply sum_le_sum
    intro k hk
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    unfold layer
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro I hi
    rcases eq_empty_or_nonempty I with rfl|ne
    · rw [emp,abs_zero]
      exact toll_nn fn dn gn _
    exact h _ ne ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hk)))
  · change (∑ j, expenses F q A j * (√V + √(e j))) ≤ _
    have s := Real.sqrt_pos.mpr vp
    apply le_of_mul_le_mul_right _ s
    rw [sum_mul,mul_assoc,Real.mul_self_sqrt vp.le]
    have per (j : Fin p) : expenses F q A j * (√V + √(e j)) * √V ≤
        ω.w j * (2*V) + ω.w j * e j := by
      rw [mul_assoc,←mul_add]
      apply mul_le_mul (cost j) _ (by positivity) (ω.nn j)
      nlinarith only [sq_nonneg (√V - √(e j)),Real.sq_sqrt vp.le,
        Real.sq_sqrt (en j),vp]
    refine (sum_le_sum fun j _ => per j).trans ?_
    rw [sum_add_distrib,←sum_mul]
    linarith only [mul_le_mul_of_nonneg_right ω.mass vp.le,pay]

theorem budget_pay (ω : Weights p C) (Y : Rows n p) :
    ∑ j, ω.w j * columnCost Y j ≤ budget n 0 ω Y := by
  rw [Correction.price_id]
  exact le_add_of_nonneg_left goal_pos.le

theorem local_size_fitted (ap : 1 ≤ A) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (emp : f ∅ = 0)
    (h : LocalSize n F q A (budget n 0 ω Y) (columnCost Y) f) :
    |tally n f| ≤ (2*C+1)*√(budget n 0 ω Y) :=
  ledger ap (budget_pos le_rfl _ _) (column_nonneg _) (budget_pay _ _) cost emp h

theorem local_size_population (ap : 1 ≤ A) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (emp : f ∅ = 0) (h : LocalSize n F q A (goalRate n p) (fun _ => 0) f) :
    |tally n f| ≤ (2*C+1)*√(goalRate n p) :=
  ledger ap goal_pos (fun _ => le_rfl) (by simpa using (goal_pos (n:=n) (p:=p)).le)
    cost emp h

end SparseRank
end Counts
end HD44.Six
