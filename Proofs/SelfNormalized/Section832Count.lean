import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

/-- Probability of the joint exceedance on J, given the law w of the random exceedance set. -/
def joint (w : Finset ι → ℝ) (J : Finset ι) : ℝ :=
  ∑ B, w B * (if J ⊆ B then 1 else 0)
def layer (f : Finset ι → ℝ) (S : Finset ι) (k : ℕ) : ℝ :=
  ∑ J ∈ S.powersetCard k, f J
def partialSum (f : Finset ι → ℝ) (S : Finset ι) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), (-1 : ℝ)^k * layer f S k

def avoid (w : Finset ι → ℝ) (S : Finset ι) :=
  ∑ B, w B * (if (S ∩ B).card = 0 then 1 else 0)
def remCount (k n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n-1).choose k : ℝ)
def remMass (w : Finset ι → ℝ) (S : Finset ι) (k : ℕ) :=
  ∑ B, w B * remCount k (S ∩ B).card

theorem joint_nn (hw : ∀ B, 0 ≤ w B) (J : Finset ι) : 0 ≤ joint w J :=
  sum_nonneg fun B _ => mul_nonneg (hw B) (by split_ifs <;> norm_num)

theorem layer_count (w : Finset ι → ℝ) (S : Finset ι) (k : ℕ) :
    layer (joint w) S k = ∑ B, w B * ((S ∩ B).card.choose k : ℝ) := by
  unfold layer joint
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← mul_sum, sum_boole]
  have he : (S.powersetCard k).filter (fun J => J ⊆ B) = (S ∩ B).powersetCard k := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  rw [he, card_powersetCard]

theorem rem_mono (hw : ∀ B, 0 ≤ w B) (h : T ⊆ S) (k : ℕ) :
    remMass w T k ≤ remMass w S k := by
  refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (hw B)
  have u : (T ∩ B).card ≤ (S ∩ B).card := card_le_card (inter_subset_inter h (Subset.refl B))
  unfold remCount
  split_ifs with a b b
  · exact le_rfl
  · positivity
  · exact (a (Nat.eq_zero_of_le_zero (u.trans_eq b))).elim
  · exact Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.sub_le_sub_right u 1))

theorem rem_nn (hw : ∀ B, 0 ≤ w B) (S : Finset ι) (k : ℕ) : 0 ≤ remMass w S k :=
  sum_nonneg fun B _ => mul_nonneg (hw B) (by unfold remCount; split_ifs <;> positivity)

theorem rem_add (w : Finset ι → ℝ) (S : Finset ι) (k : ℕ) :
    remMass w S (k+1) + remMass w S k = layer (joint w) S (k+1) := by
  rw [layer_count]
  unfold remMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  rw [← mul_add]
  congr 1
  cases (S ∩ B).card with
  | zero => simp [remCount, Nat.choose_eq_zero_of_lt]
  | succ n => simp [remCount, Nat.choose_succ_succ, add_comm]

theorem rem_init (w : Finset ι → ℝ) (S : Finset ι) :
    avoid w S + remMass w S 0 = layer (joint w) S 0 := by
  rw [layer_count]
  unfold avoid remMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  cases (S ∩ B).card <;> simp [remCount]

theorem rem_change (hw : ∀ B, 0 ≤ w B) (h : T ⊆ S) (k : ℕ) (h0 : k=0 → S=T) :
    |remMass w S k - remMass w T k| ≤ layer (joint w) S k - layer (joint w) T k := by
  rw [abs_of_nonneg (sub_nonneg.mpr (rem_mono hw h k))]
  cases k with
  | zero => simp [h0 rfl]
  | succ n =>
    rw [← rem_add, ← rem_add]
    linarith only [rem_mono hw h n]
#print axioms rem_change
end OrdinaryWildThreeHalves.AdaptiveSieve
