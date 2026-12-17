import SelfNormalized.Section832Bound
import Mathlib.Data.Nat.Choose.Sum
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {z : ℝ}
def generating (w : Finset ι → ℝ) (z : ℝ) :=
  ∑ J, w J * (1+z)^J.card

def cover (w : Finset ι → ℝ) (a : ℝ) (J : Finset ι) := a^J.card * joint w J

theorem cover_nn (hw : ∀ J, 0 ≤ w J) (zn : 0 ≤ z) (J : Finset ι) :
    0 ≤ cover w z J := mul_nonneg (pow_nonneg zn _) (joint_nn hw J)

theorem cover_sum (w : Finset ι → ℝ) (z : ℝ) :
    (∑ J, cover w z J) = generating w z := by
  unfold cover joint generating
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  calc
    _ = w B * (∑ J ∈ B.powerset, z^J.card) := by
      have eq : univ.filter (fun J => J ⊆ B) = B.powerset := by ext J; simp
      rw [← eq,sum_filter,mul_sum]
      apply sum_congr rfl
      intro J _
      split_ifs <;> ring
    _ = _ := by
      have h := prod_one_add (s:=B) (f:=fun _ => z)
      simpa only [prod_const] using congrArg (fun q => w B*q) h.symm

theorem layer_cover (hw : ∀ J, 0 ≤ w J) {a : ℝ} (an : 0 ≤ a) (S : Finset ι) (m : ℕ) :
    layer (cover w a) S m ≤ (1/2:ℝ)^m * generating w (2*a) := by
  rw [← cover_sum, mul_sum]
  have g := cover_nn hw (show 0 ≤ 2*a by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.powersetCard m))
    (fun J _ _ => mul_nonneg (by positivity) (g J)))
  apply sum_le_sum
  intro J h
  unfold cover
  rw [(mem_powersetCard.mp h).2, ← mul_assoc, ← mul_pow,show 1/2*(2*a)=a by ring]

theorem levels_cover (hw : ∀ J, 0 ≤ w J) {a : ℝ} (an : 0 ≤ a) (S : Finset ι) (m : ℕ) :
    (∑ k ∈ range (m+1), layer (cover w a) S k) ≤ generating w a := by
  rw [← cover_sum]
  have q (k : ℕ) : layer (cover w a) S k =
      ∑ J : Finset ι, if J ∈ S.powersetCard k then cover w a J else 0 := by
    rw [← sum_filter, show univ.filter (fun J => J ∈ S.powersetCard k) = S.powersetCard k from by ext; simp];rfl
  simp_rw [q]
  rw [sum_comm]
  apply sum_le_sum
  intro J _
  refine le_trans (b:=∑ k ∈ range (m+1), if J.card = k then cover w a J else 0) ?_ ?_
  · apply sum_le_sum
    intro k _
    split_ifs with b c c
    · exact le_rfl
    · exact (c (mem_powersetCard.mp b).2).elim
    · exact cover_nn hw an _
    · exact le_rfl
  · rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact cover_nn hw an _
#print axioms levels_cover

end OrdinaryWildThreeHalves.AdaptiveSieve
