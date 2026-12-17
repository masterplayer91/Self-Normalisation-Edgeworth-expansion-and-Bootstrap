import HD44.DerivativeTests
import HD44.EmpiricalStrips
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

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

/-- Only the final layer needs a majorant. -/
structure FaceEstimate (μ : Measure Ω) (X : Ω → Finset (Fin p)) (n : ℕ)
    (F : Mat p) (q A T κ V : ℝ) (e : Fin p → ℝ) (φ : Sheet p) : Prop where
  last : ∀ I : Finset (Fin p), I.card = order n p → |φ I| ≤ cover (table F q) A I
  approx : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    |μ.real {x | I ⊆ X x} - φ I| ≤ localError n F q A T κ V e I

def layerPrice (A K T : ℝ) := price K T (exp 4*A) + 2*(incidencePrice A K T+1)

theorem last_face_cost (ku : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (an : 0 ≤ A)
    (rv : goalRate n p ≤ V) :
    layer (cover (table F q) A) univ (order n p) ≤ price K T (exp 4*A)*V := by
  have vn := goal_pos.le.trans rv
  have r := generating_bound ku law fac loc le_rfl (by positivity : 0 ≤ exp 4*A)
  rw [← cover_sum] at r
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r vn)
  rw [sum_mul]
  have gg := cover_nn (table_nn F q) (by positivity : 0 ≤ exp 4*A)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.powersetCard (order n p))) (fun J _ _ => mul_nonneg (gg J) vn))
  apply sum_le_sum
  intro I hi
  have h : 1 ≤ V * (exp 4)^I.card := by
    rw [(mem_powersetCard.mp hi).2]
    exact order_rate.trans (mul_le_mul_of_nonneg_right rv (by positivity))
  refine (le_mul_of_one_le_left (cover_nn (table_nn F q) an I) h).trans_eq ?_
  unfold cover
  rw [mul_pow];ring

theorem face_sum (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A)
    (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (sum : ∑ j, expenses F q A j * e j ≤ V)
    (xm : ∀ I, MeasurableSet (X ⁻¹' {I})) (unit : φ ∅ = 1)
    (test : FaceEstimate μ X n F q A T κ V e φ) :
    |μ.real {x | X x = ∅} - tally n φ| ≤ layerPrice A K T * V := by
  let w := patterns μ X
  let g := cover (table F q) A
  let z := toll (factorCost A) (losses V e) g
  let m := order n p
  have vn := goal_pos.le.trans rv
  have a1 : 1 ≤ A := by linarith
  have an : 0 ≤ A := by linarith
  have ln : ∀ j, 0 ≤ losses V e j := fun j => add_nonneg vn (en j)
  have gn := cover_nn (table_nn F q) an
  have zn : ∀ I, 0 ≤ z I := toll_nn (fc_nn a1) ln gn
  have err (k) (hk : k ≤ m) :
      |layer (joint w) univ k - layer φ univ k| ≤ layer z univ k := by
    unfold layer
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro I hi
    rw [show joint w I = _ from patterns_joint μ X xm I]
    rcases eq_empty_or_nonempty I with h|h
    · subst I;simpa [unit] using zn ∅
    exact (test.approx I h ((mem_powersetCard.mp hi).2.le.trans hk)).trans
      (local_charge kp law fac loc ap rv en h)
  have cost : (∑ k ∈ range (m+1), layer z univ k) ≤ (incidencePrice A K T+1)*V := by
    refine (all_tolls (fc_nn a1) ln gn univ m).trans ?_
    change (∑ j, expenses F q A j * (V+e j)) ≤ _
    simp only [mul_add,sum_add_distrib,← sum_mul,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (total_expenses ku law fac loc a1) vn) sum
  have last : layer (joint w) univ m ≤ (incidencePrice A K T+1)*V + price K T (exp 4*A)*V := by
    have l := (single_le_sum (f:=layer z univ)
      (fun i _ => sum_nonneg fun J _ => zn J) (mem_range.mpr (Nat.lt_succ_self m))).trans cost
    have u : layer φ univ m ≤ price K T (exp 4*A)*V := by
      refine le_trans ?_ (last_face_cost ku law fac loc an rv)
      exact sum_le_sum fun I hi => (le_abs_self _).trans (test.last I (mem_powersetCard.mp hi).2)
    linarith only [u,l,(abs_le.mp (err m le_rfl)).2]
  have dif : |partialSum (joint w) univ m - partialSum φ univ m| ≤ (incidencePrice A K T+1)*V := by
    unfold partialSum
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans cost)
    intro k hk
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact err k (Nat.le_of_lt_succ (mem_range.mp hk))
  have eq : μ.real {x | X x = ∅} = avoid w univ := by
    simp [w,patterns_avoid μ X xm]
  rw [eq]
  have mp : 0 < m := by obtain ⟨i,hi⟩ := odd_order n p;unfold m;omega
  refine (abs_sub_le _ (partialSum (joint w) univ m) _).trans
    ((add_le_add ((finite_remainder (w:=w) (fun _ => measureReal_nonneg) m mp).trans last) dif).trans_eq ?_)
  unfold layerPrice;ring

end SparseRank
end Counts
end HD44.Six
