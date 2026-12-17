import Self_Normalized_Bootstrap
open Finset Function
noncomputable section
namespace SelfNormalized.EmpiricalMomentBias
theorem collision_count (n m:ℕ):
    let B:=univ.filter (fun f:Fin (m+1)→Fin n=>¬Injective f)
    B.card≤(m+1)^2*n^m:=by
  classical
  intro B
  have witness (f:B):∃i j:Fin (m+1),i≠j ∧ f.val i=f.val j:=by
    have bad:¬Injective f.val:=(mem_filter.mp f.property).2
    by_contra! none
    exact bad (fun i j e=>by by_contra h;exact none i j h e)
  choose i j apart matchv using witness
  let encode (f:B):Fin (m+1)×Fin (m+1)×(Fin m→Fin n):=(i f,j f,fun k=>f.val ((i f).succAbove k))
  have one:Injective encode:=by
    intro f g eq
    have p:i f=i g:=congrArg Prod.fst eq
    have q:j f=j g:=congrArg (fun z=>z.2.1) eq
    have keep:(fun k=>f.val ((i f).succAbove k))=(fun k=>g.val ((i g).succAbove k)):=congrArg (fun z=>z.2.2) eq
    rw [←p] at keep
    have ok (k:Fin (m+1))(away:k≠i f):f.val k=g.val k:=by
      obtain ⟨u,rfl⟩:=Fin.exists_succAbove_eq away
      exact congrFun keep u
    apply Subtype.ext;funext k
    by_cases h:k=i f
    · subst k
      calc f.val (i f)=f.val (j f):=matchv _
           _=g.val (j f):=ok _ (apart f).symm
           _=g.val (i f):=by rw [p,q,matchv g]
    · exact ok k h
  have h:=Fintype.card_le_of_injective encode one
  simpa [pow_two,mul_assoc] using h
end SelfNormalized.EmpiricalMomentBias
