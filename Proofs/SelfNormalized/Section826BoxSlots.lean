import SelfNormalized.Section826GramSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (liftIndices)

theorem linearSlot_surj (p:ℕ):Function.Surjective (linearSlot (p:=p)):=by
  intro u
  let e:=exponentAt p 4 u.1
  have h:∑i,(e i:ℕ)=1:=(Finset.mem_filter.mp u.2).2
  obtain ⟨j,hj⟩:∃j,(e j:ℕ)≠0:=by
    by_contra! z
    simp [z] at h
  have eq:(e j:ℕ)=1:=by
    have l: (e j:ℕ)≤∑i,(e i:ℕ):=Finset.single_le_sum (f:=fun i=>(e i:ℕ)) (fun _ _=>Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  have all(i:Fin p) (ij:i≠j):(e i:ℕ)=0:=by
    have k:=Finset.sum_le_sum_of_subset (f:=fun i=>(e i:ℕ))
      (Finset.subset_univ ({i,j}:Finset (Fin p)))
    rw [Finset.sum_pair ij,h,eq] at k
    omega
  refine ⟨j,Subtype.ext ?_⟩
  apply (liftIndices p 4).equivFin.symm.injective
  apply Subtype.ext
  change exponentAt p 4 (linearSlot j).val=e
  unfold linearSlot monomialSlot exponentAt
  simp only [Equiv.symm_apply_apply]
  funext i
  apply Fin.ext
  by_cases ij:i=j
  · subst i;simp only [if_pos rfl]; exact eq.symm
  simp only [if_neg ij]
  exact (all i ij).symm

theorem linearSlot_inj (p:ℕ):Function.Injective (linearSlot (p:=p)):=by
  intro j k h
  let x:Fin p→ℝ:=fun i=>if i=j then 1 else 0
  have id:=raw_linearSlot j x
  rw [h,raw_linearSlot] at id
  by_contra ne
  simp [x,Ne.symm ne] at id

def linearEquiv (p:ℕ):Fin p ≃ degreeSlots p 1:=
  Equiv.ofBijective linearSlot ⟨linearSlot_inj p,linearSlot_surj p⟩

#print axioms linearEquiv

end SelfNormalized.TwoRunBounds
end
