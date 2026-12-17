import SelfNormalized.Section825RunDesign
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

section
open Finset
variable (b v:Fin n→ℂ) (S:Finset (Fin n)) (k:ℕ) (t:ℝ)

def layer (t:ℝ) := ∑ D ∈ S.powersetCard k,
    (∏ i∈D, v i) * ∏ i∈S \ D, (b i+(t:ℂ)*v i)

theorem layer_zero : layer b v S 0 t=∏i∈S,(b i+(t:ℂ)*v i):=by
  simp [layer]

theorem layer_add {a:Fin n} (sa:a∉S):
    layer b v (insert a S) (k+1) t =
      (b a+(t:ℂ)*v a)*layer b v S (k+1) t + v a*layer b v S k t:=by
  have out {D:Finset (Fin n)} {j:ℕ} (h:D∈S.powersetCard j) : a∉D :=
    fun m=>sa ((mem_powersetCard.mp h).1 m)
  have ds : Disjoint (S.powersetCard k.succ) ((S.powersetCard k).image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro D hd hi
    obtain ⟨E,_,rfl⟩:=mem_image.mp hi
    exact out hd (mem_insert_self ..)
  have inj:Set.InjOn (insert a) (S.powersetCard k : Set (Finset (Fin n))) := by
    intro D hD E hE eq
    have e:=congrArg (fun z:Finset (Fin n)=>z.erase a) eq
    simpa only [Finset.erase_insert (out hD),Finset.erase_insert (out hE)] using e
  unfold layer
  rw [powersetCard_succ_insert sa,Finset.sum_union ds,Finset.sum_image inj,
    Finset.mul_sum,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro D hD
    have id:insert a S \ D = insert a (S \ D):=by
      ext i
      simp only [mem_insert,mem_sdiff]
      by_cases h:i=a
      · subst i;simp [out hD]
      simp [h]
    rw [id,Finset.prod_insert (by simp [sa])]
    ring
  apply Finset.sum_congr rfl
  intro D hD
  have id:insert a S \ insert a D = S \ D:=by
    ext i
    by_cases h:i=a
    · subst i;simp [sa]
    simp [h]
  rw [id,Finset.prod_insert (out hD)]
  ring

theorem layer_empty (j:ℕ) : layer b v ∅ (j+1) t=0:=by
  unfold layer
  rw [Finset.powersetCard_eq_empty.mpr (by simp)]
  simp

theorem layer_deriv (S:Finset (Fin n)) (k:ℕ):
    HasDerivAt (layer b v S k) (((k:ℂ)+1)*layer b v S (k+1) t) t:=by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [layer_empty,mul_zero]
    cases k with
    | zero =>
      have eq:layer b v ∅ 0=fun _=>1:=funext fun z=>by simp [layer_zero]
      rw [eq];exact hasDerivAt_const ..
    | succ k =>
      rw [show layer b v ∅ (k+1)=fun _=>0 from funext fun z=>layer_empty b v z k]
      exact hasDerivAt_const ..
  | @insert a S sa ih =>
    have e:HasDerivAt (fun z:ℝ=>b a+(z:ℂ)*v a) (v a) t:=by
      simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const (v a)).const_add (b a))
    cases k with
    | zero =>
      have eq:layer b v (insert a S) 0 =
          fun z:ℝ=>(b a+(z:ℂ)*v a)*layer b v S 0 z:=funext fun z=>by
        rw [layer_zero,layer_zero,prod_insert sa]
      rw [eq,layer_add b v S 0 t sa]
      convert e.mul (ih 0) using 1
      <;> norm_num <;> ring
    | succ k =>
      have eq:layer b v (insert a S) (k+1) =
          fun z:ℝ=>(b a+(z:ℂ)*v a)*layer b v S (k+1) z + v a*layer b v S k z:=
            funext fun z=>layer_add b v S k z sa
      rw [eq,layer_add b v S (k+1) t sa]
      convert (e.mul (ih (k+1))).add ((ih k).const_mul (v a)) using 1
      <;> push_cast <;> ring
end
end SelfNormalized.TwoRunBounds
end
