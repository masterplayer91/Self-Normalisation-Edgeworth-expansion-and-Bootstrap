import SelfNormalized.Section825RunSelect
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p : ℕ} {K:ℝ}

open Finset in
/-- Marking a row and then deleting the mark embeds a subset of size k+1
into a marked index and a subset of size k. This counts every distinct
marked configuration once. -/
theorem marked_sets (f g:Fin n→ℝ) (hn:∀i,0≤f i) (gn:∀i,0≤g i) (k:ℕ) :
    (∑ D∈(univ:Finset (Fin n)).powersetCard (k+1),(∏i∈D,f i)*(∑i∈D,g i)) ≤
      (∑ i,f i*g i)*(∑ i,f i)^k:=by
  let S:=(univ:Finset (Fin n)).powersetCard (k+1)
  let H (i:Fin n):=S.filter (fun D=>i∈D)
  have swap:(∑ D∈S,(∏i∈D,f i)*(∑i∈D,g i))=
      ∑i,∑D∈H i,(∏j∈D,f j)*g i:=by
    simp only [H,sum_filter]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro D _
    rw [←sum_filter,show (univ.filter fun i=>i∈D)=D by ext;simp,mul_sum]
  rw [swap,sum_mul]
  apply sum_le_sum
  intro i _
  let E:=fun D:Finset (Fin n)=>D.erase i
  have mem {D:Finset (Fin n)} (hd:D∈H i):i∈D:=(mem_filter.mp hd).2
  have inj:Set.InjOn E (H i:Set (Finset (Fin n))):=by
    intro D hd B hb eq
    have r:=congrArg (insert i) eq
    simpa only [E,insert_erase (mem hd),insert_erase (mem hb)] using r
  have sub:(H i).image E⊆(univ:Finset (Fin n)).powersetCard k:=by
    intro D hd
    obtain ⟨B,hb,rfl⟩:=mem_image.mp hd
    have card:B.card=k+1:=(mem_powersetCard.mp (mem_filter.mp hb).1).2
    exact mem_powersetCard.mpr ⟨subset_univ _,
      (card_erase_of_mem (mem hb)).trans (by rw [card,Nat.add_sub_cancel])⟩
  have le:(∑D∈(H i).image E,∏ j∈D,f j)≤(∑j,f j)^k:=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>prod_nonneg fun j _=>hn j)).trans
      (select_le_power f hn univ k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (mul_nonneg (hn i) (gn i)))
  rw [sum_image inj,mul_sum]
  apply sum_le_sum
  intro D hd
  rw [show f i*g i*(∏j∈E D,f j)=f i*(∏j∈D.erase i,f j)*g i by unfold E;ring,
    mul_prod_erase _ _ (mem hd)]

#print axioms marked_sets

end SelfNormalized.TwoRunBounds
end
