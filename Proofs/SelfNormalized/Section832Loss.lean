import SelfNormalized.Section832Count
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {A : ℕ → Finset ι}

def lost (f : Finset ι → ℝ) (S T : Finset ι) (k : ℕ) :=
  ∑ J ∈ S.powersetCard k, if J ⊆ T then 0 else |f J|

theorem lost_nn (f : Finset ι → ℝ) (S T : Finset ι) (k : ℕ) :
    0 ≤ lost f S T k := sum_nonneg fun J _ => by split_ifs <;> positivity

theorem layer_mono (en : ∀ J, 0 ≤ e J) (sub : T ⊆ S) (k : ℕ) :
    layer e T k ≤ layer e S k := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun J _ _ => en J)
  intro J q
  obtain ⟨h,u⟩ := mem_powersetCard.mp q
  exact mem_powersetCard.mpr ⟨h.trans sub,u⟩

theorem cut_eq (f : Finset ι → ℝ) (sub : T ⊆ S) (k : ℕ) :
    layer f S k - layer f T k =
      ∑ J ∈ S.powersetCard k, if J ⊆ T then 0 else f J := by
  have b : (S.powersetCard k).filter (fun J => J ⊆ T) = T.powersetCard k := by
    ext J
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
  unfold layer
  rw [← b,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun J _ => by split_ifs <;> simp

theorem cut_bound (f : Finset ι → ℝ) (sub : T ⊆ S) (k : ℕ) :
    |layer f S k - layer f T k| ≤ lost f S T k := by
  rw [cut_eq f sub]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun J _ => by split_ifs <;> simp)

theorem lost_sub (f : Finset ι → ℝ) (sub : T ⊆ S) (V : Finset ι) (k : ℕ) :
    lost f T V k ≤ lost f S V k :=
  layer_mono (e:=fun J => if J ⊆ V then 0 else |f J|) (fun J => by dsimp only;split_ifs <;> positivity) sub k

def tested (w f e : Finset ι → ℝ) (T : Finset ι) (k : ℕ) :=
  ∀ J ∈ T.powersetCard k, |joint w J - f J| ≤ e J

theorem tested.compare (h : tested w f e T k) (en : ∀ J, 0 ≤ e J) (sub : T ⊆ S) :
    |layer (joint w) T k - layer f S k| ≤ layer e S k + lost f S T k := by
  have u : |layer (joint w) T k - layer f T k| ≤ layer e T k := by
    unfold layer
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  exact (abs_sub_le _ (layer f T k) _).trans
    (add_le_add (u.trans (layer_mono en sub k)) (by rw [abs_sub_comm];exact cut_bound f sub k))

theorem tested.change (h : tested w f e T k) (hw : ∀ J, 0 ≤ w J)
    (en : ∀ J, 0 ≤ e J) (sub : T ⊆ S) {V : Finset ι} (vs : V ⊆ T) (h0 : k=0 → T=V) :
    |remMass w T k - remMass w V k| ≤ layer e S k + lost f S V k := by
  refine (rem_change hw vs k h0).trans ?_
  rw [cut_eq _ vs]
  refine le_trans ?_ (add_le_add (layer_mono en sub k) (lost_sub f sub V k))
  unfold layer lost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro J hJ
  split_ifs
  · simpa using en J
  · linarith only [(abs_le.mp (h J hJ)).2,le_abs_self (f J)]

theorem tested.last (h : tested w f e T k) (hw : ∀ J, 0 ≤ w J)
    (en : ∀ J, 0 ≤ e J) (sub : T ⊆ S) (pos : 1 ≤ k) :
    remMass w T k ≤ layer e S k + layer (fun J => |f J|) S k := by
  have u : remMass w T k ≤ layer (joint w) T k := by
    cases k with
    | zero => omega
    | succ r =>
      rw [← rem_add]
      exact le_add_of_nonneg_right (rem_nn hw _ _)
  refine u.trans (le_trans ?_ (add_le_add (layer_mono en sub k)
    (layer_mono (e:=fun J => |f J|) (fun _ => abs_nonneg _) sub k)))
  unfold layer
  rw [← sum_add_distrib]
  exact sum_le_sum fun J hJ => by linarith only [(abs_le.mp (h J hJ)).2,le_abs_self (f J)]
#print axioms tested.change

end OrdinaryWildThreeHalves.AdaptiveSieve
