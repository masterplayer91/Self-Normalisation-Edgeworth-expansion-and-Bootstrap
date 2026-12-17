import IidWordSymbol
import Outer

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.RowCoefficient
open Specification Experiments ProjectionDisk OperatorCylinder

theorem termsAt_group {p} (T:Terms p) (z:Slot p→ℂ) (S:Finset (List (Slot p))) (support:∀e∈T,e.2∈S):
    termsAt z T=∑ w∈S,(wordCoefficient T w:ℂ)*(w.map z).prod := by
  classical
  induction T with
  | nil=>simp [termsAt,wordCoefficient]
  | cons e T ih=>
    have ss:=support e (by simp)
    have de (w:List (Slot p)):wordCoefficient (e::T) w=(if e.2=w then e.1 else 0)+wordCoefficient T w := by simp [wordCoefficient]
    simp only [de,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,←ih (fun x hx=>support x (by simp [hx]))]
    change (e.1:ℂ)*(e.2.map z).prod+termsAt z T=_+termsAt z T
    congr 1
    simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_eq,if_pos ss]
theorem termsAt_ext {p} (T U:Terms p) (z:Slot p→ℂ) (hs:∀w,wordCoefficient T w=wordCoefficient U w):
    termsAt z T=termsAt z U := by
  let S:=((T++U).map Prod.snd).toFinset
  rw [termsAt_group T z S (fun e he=>List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) (List.mem_append_left _ he))),
      termsAt_group U z S (fun e he=>List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) (List.mem_append_right _ he)))]
  simp only [hs]

def gaussianPairTerms {p} (P:RowLaw p):Terms p :=
    realTerms (fun ij:Fin p×Fin p=>correl P ij.1 ij.2/2) (fun ij=>[.inl ij.1,.inl ij.2])
theorem gaussianPairWord {p} (P:RowLaw p) (w:List (Slot p)):
    wordCoefficient (gaussianPairTerms P) w=gaussianWord P w := by
  unfold gaussianPairTerms realTerms wordCoefficient
  simp only [List.map_map,Finset.sum_map_toList,Function.comp_apply]
  by_cases e:∃i j:Fin p,w=[.inl i,.inl j]
  · obtain ⟨i,j,rfl⟩:=e
    rw [Finset.sum_eq_single (i,j)]
    · simp [gaussianWord]
    · intro k _ ne
      have no:([.inl k.1,.inl k.2]:List (Slot p))≠[.inl i,.inl j]:=by
        intro he;apply ne;simpa [Prod.ext_iff] using he
      simp [no]
    · simp
  · rw [Finset.sum_eq_zero (fun k _=>if_neg (fun eq=>e ⟨k.1,k.2,eq.symm⟩))]
    cases w with
    | nil=>rfl
    | cons i v=>cases i with
      | inr i=>rfl
      | inl i=>cases v with
        | nil=>rfl
        | cons j v=>cases j with
          | inr j=>rfl
          | inl j=>cases v with
            | nil=>exact False.elim (e ⟨i,j,rfl⟩)
            | cons j v=>rfl
theorem gaussianPairAt {p} (P:RowLaw p) (z:Slot p→ℂ) :
    termsAt z (gaussianPairTerms P)=(∑i,∑j,z (.inl i)*z (.inl j)*(correl P i j:ℂ))/2 := by
  simp only [termsAt,gaussianPairTerms,realTerms,List.map_map,Finset.sum_map_toList,Function.comp_apply,
    Fintype.sum_prod_type,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Finset.sum_div,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem true_log_quadratic {p} (P:RowLaw p) (std:standardRows P) (z:Slot p→ℂ) {d:ℕ} (hd:d≤2):
    termsAt z (logRow P d)=if d=2 then (∑i,∑j,z (.inl i)*z (.inl j)*(correl P i j:ℂ))/2 else 0 := by
  let C:=if d=2 then gaussianPairTerms P else []
  have eq (w:List (Slot p)):wordCoefficient (logRow P d) w=wordCoefficient C w := by
    by_cases gr:grade degree w=d
    · have same:wordCoefficient (logRow P d) w=gaussianWord P w := by
        simpa only [cw,gr] using gaussianCancellation P std w (gr.trans_le hd)
      rw [same]
      by_cases e:d=2
      · simp [C,e,gaussianPairWord]
      · have no:gaussianWord P w=0 :=by
          cases w with
          | nil=>rfl
          | cons a v=>cases a with
            | inr i=>rfl
            | inl i=>cases v with
              | nil=>rfl
              | cons a v=>cases a with
                | inr j=>rfl
                | inl j=>cases v with
                  | nil=>exact False.elim (e (by simpa [grade,degree] using gr.symm))
                  | cons z l=>rfl
        simp [C,e,no,wordCoefficient]
    · have h0:wordCoefficient (logRow P d) w=0 :=by simp [logRowExact,gr]
      rw [h0];by_cases e:d=2
      · simp only [C,if_pos e,gaussianPairWord]
        cases w with
        | nil=>rfl
        | cons a v=>cases a with
          | inr i=>rfl
          | inl i=>cases v with
            | nil=>rfl
            | cons a v=>cases a with
              | inr j=>rfl
              | inl j=>cases v with
                | nil=>exact False.elim (gr (by simp [grade,degree,e]))
                | cons z l=>rfl
      · simp [C,e,wordCoefficient]
  rw [termsAt_ext _ _ z eq]
  split_ifs with ed
  · simpa only [C,if_pos ed] using gaussianPairAt P z
  · simp [C,ed,termsAt]
end SelfNormalized.RowCoefficient
