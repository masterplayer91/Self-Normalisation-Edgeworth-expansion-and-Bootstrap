import SelfNormalized.Section819MaskCost
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (Parameters Data curve)
open SelfNormalized.Experiments (maximum)
variable {k l n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c s:ℝ}
set_option maxHeartbeats 1600000

/-- Weighted indicators built on either one or two groups are invariant under
the common sign change used by the absolute maximum strip bound. -/
theorem mask_group_inv (A:Matrix (Fin p) (Fin p) ℝ) (x:Rows k p) (n:ℕ) (s z c:ℝ):
    unionBill A s z (groupOmit n p c) (rows (negs p) x)=unionBill A s z (groupOmit n p c) x:=by
  unfold unionBill
  refine sum_congr rfl ?_
  intro J _
  have eq(j:Fin p):rows (negs p) x∈groupOmit n p c j↔x∈groupOmit n p c j:=omitted_iff _ _ _ _ _ _ _
  let E:Set (Rows k p):=⋃j∈J,groupOmit n p c j
  have e:rows (negs p) x∈E↔x∈E:=by simp only [E,Set.mem_iUnion,eq]
  by_cases b:x∈E
  · rw [Set.indicator_of_mem (e.mpr b),Set.indicator_of_mem b]
  · rw [Set.indicator_of_not_mem (mt e.mp b),Set.indicator_of_not_mem b]

/-- The same 25 balancing groups cover the full weighted loss. A group
is selected after summing all intersection weights. -/
theorem mask_find_group (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (zn:0≤z)
    (e:Blocks→Equiv.Perm (Fin (k+l)))
    (cov:∀a:Blocks,block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l (e a))
    (x:Rows (k+l) p) (c:ℝ):
    ∃a:Blocks,maskBill A s z c x≤25*unionBill A s z (groupOmit (k+l) p c) (batch e a x):=by
  classical
  let E:=fun J:Finset (Fin p)=>(⋃j∈J,groupOmit (k:=k) (k+l) p c j)
  let F:=fun a J=>(E J).indicator (fun _=>(1:ℝ)) (batch e a x)
  let f:=fun a:Blocks=>unionBill A s z (groupOmit (k+l) p c) (batch e a x)
  have fn(a J):0≤F a J:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have sub:maskBill A s z c x≤∑a,f a:=by
    rw [mask_as_union]
    unfold f unionBill
    rw [Finset.sum_comm]
    refine sum_le_sum ?_
    intro J _
    rw [←Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nn zn A s J)
    by_cases u:x∈⋃j∈J,omittedColumn c j
    · rw [Set.indicator_of_mem u]
      simp only [Set.mem_iUnion] at u
      obtain ⟨j,hj,m⟩:=u
      obtain ⟨a,ha⟩:=witness e cov x c j m
      have ha':batch e a x∈E J:=Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,ha⟩⟩
      apply le_trans _ (Finset.single_le_sum (f:=fun i=>F i J) (fun i _=>fn i J) (Finset.mem_univ a))
      exact (Set.indicator_of_mem ha' (f:=fun _=>(1:ℝ))).symm.le
    · rw [Set.indicator_of_not_mem u]
      exact Finset.sum_nonneg fun i _=>fn i J
  obtain ⟨i,_,big⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,sub.trans ?_⟩
  have h:=Finset.sum_le_sum big
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  exact h

end OrdinaryWildThreeHalves.EvenFit
