import RawSecondWord
open MeasureTheory Finset Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments RowCoefficient OperatorCylinder CubeTensorMoments

def fourth {p} (P:RowLaw p)(i j k l:Fin p):ℝ:=∫x:Vec p,x i*x j*x k*x l ∂(P:Measure _)

def fourthWordModel {p}(R:Matrix (Fin p) (Fin p) ℝ)(U:Fin p→Fin p→Fin p→Fin p→ℝ): List (Slot p) → ℝ
 | [.inr i,.inr j] => (U i i j j-1)/2
 | [.inr k,.inl i,.inl j] | [.inl i,.inr k,.inl j] | [.inl i,.inl j,.inr k] => (U i j k k-R i j)/6
 | [.inl i,.inl j,.inl k,.inl l] => U i j k l/24 - R i j*R k l/8
 | _ => 0

private theorem singleZero {p} (P:RowLaw p) (std:standardRows P) (j:Slot p):raw P [j].get=0:=by
  cases j with
  | inl i=> simpa [raw,mix,Fin.prod_univ_succ,feature] using (std i).1
  | inr i=>
    have e:(∫x:Vec p,x i^2 ∂(P:Measure (Vec p)))=1:=by simpa [correl,pow_two] using (std i).2
    have it:Integrable (fun x:Vec p=>x i^2) (P:Measure (Vec p)):=by
      by_contra h;rw [integral_undef h] at e;norm_num at e
    simp [raw,mix,Fin.prod_univ_succ,feature,integral_sub it (integrable_const _),e]

private theorem mixList {p} (w:List (Slot p)) (x:Vec p):mix w.get x=(w.map (feature x)).prod:=by
  rw [mix,←List.prod_ofFn]
  change (List.ofFn ((feature x) ∘ w.get)).prod=_
  rw [←List.map_ofFn,List.ofFn_get]

private theorem pairI {p}(P:RowLaw p){M:ℝ}(m:momentBound P 4 M)(i j:Fin p):
    Integrable (fun x:Vec p=>x i*x j) (P:Measure _):=by
  have h:=MomentJets.self_agreement P (D:=4) (by decide) m
  convert (h [i,j] (by simp)).1 using 1;funext x;simp [MomentJets.raw]

private theorem fourI {p}(P:RowLaw p){M:ℝ}(m:momentBound P 4 M)(i j k l:Fin p):
    Integrable (fun x:Vec p=>x i*x j*x k*x l) (P:Measure _):=by
  have h:=MomentJets.self_agreement P (D:=4) (by decide) m
  convert (h [i,j,k,l] (by simp)).1 using 1;funext x;simp [MomentJets.raw,mul_assoc]

private theorem rr {p}(P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 4 M)(i j:Fin p):
    raw P ([.inr i,.inr j]:List (Slot p)).get=(fourth P i i j j-1)/2:=by
  have e(x:Vec p):(x i^2-1)*(x j^2-1)=x i*x i*x j*x j-x i*x i-x j*x j+1:=by ring
  have vv (k:Fin p):(∫x:Vec p,x k*x k ∂(P:Measure _))=1:=(std k).2
  have a0:=((fourI P m i i j j).sub (pairI P m i i)).sub (pairI P m j j)
  have base:raw P ([.inr i,.inr j]:List (Slot p)).get=(∫x:Vec p,(x i^2-1)*(x j^2-1) ∂(P:Measure _))/2:=by simp [raw,mixList,feature,Nat.factorial]
  rw [base]
  simp_rw [e]
  have a1:Integrable (fun x:Vec p=>x i*x i*x j*x j-x i*x i-x j*x j) (P:Measure _):=a0
  have a2:Integrable (fun x:Vec p=>x i*x i*x j*x j-x i*x i) (P:Measure _):=(fourI P m i i j j).sub (pairI P m i i)
  rw [integral_add a1 (integrable_const (1:ℝ)),integral_sub a2 (pairI P m j j),
      integral_sub (fourI P m i i j j) (pairI P m i i),vv i,vv j]
  simp [fourth,Nat.factorial] <;> ring

private theorem rll {p}(P:RowLaw p){M:ℝ}(m:momentBound P 4 M)(i j k:Fin p):
    (∫x:Vec p,x i*x j*x k*x k-x i*x j ∂(P:Measure _))=fourth P i j k k-correl P i j:=
  integral_sub (fourI P m i j k k) (pairI P m i j)

private theorem raw3 {p}(P:RowLaw p){M:ℝ}(m:momentBound P 4 M)(i j k:Fin p):
    let z:=(fourth P i j k k-correl P i j)/6
    raw P ([.inr k,.inl i,.inl j]:List (Slot p)).get=z ∧
    raw P ([.inl i,.inr k,.inl j]:List (Slot p)).get=z ∧
    raw P ([.inl i,.inl j,.inr k]:List (Slot p)).get=z:=by
  have a(x:Vec p):(x k^2-1)*(x i*x j)=x i*x j*x k*x k-x i*x j:=by ring
  have b(x:Vec p):x i*((x k^2-1)*x j)=x i*x j*x k*x k-x i*x j:=by ring
  have c(x:Vec p):x i*(x j*(x k^2-1))=x i*x j*x k*x k-x i*x j:=by ring
  simp [raw,mixList,feature,Nat.factorial,a,b,c,rll P m]

private theorem raw4 {p}(P:RowLaw p)(i j k l:Fin p):
    raw P ([.inl i,.inl j,.inl k,.inl l]:List (Slot p)).get=fourth P i j k l/24:=by
  simp [raw,mixList,feature,Nat.factorial,fourth,mul_assoc] <;> ring

private theorem raw2 {p}(P:RowLaw p)(i j:Fin p):
    raw P ([.inl i,.inl j]:List (Slot p)).get=correl P i j/2:=by
  simp [raw,mixList,feature,Nat.factorial,correl]

set_option maxHeartbeats 4000000 in
theorem quartic_word {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 4 M)(w:List (Slot p)):
    (if grade degree w=4 then cw P w else 0)=fourthWordModel (correl P) (fourth P) w:=by
  by_cases eq:grade degree w=4
  · rw [if_pos eq]
    have le:= (lengthLeDegree w).trans eq.le
    match w with
    | []=>simp [grade] at eq
    | [a]=>cases a <;> simp [grade,degree] at eq
    | [a,b]=>cases a <;> cases b <;> simp [grade,degree] at eq <;>
        simp [cw,logRowExact,grade,degree,wordPower,Finset.sum_range_succ,logScale,singleZero P std,fourthWordModel,rr P std m]
    | [a,b,c]=>cases a <;> cases b <;> cases c <;> simp [grade,degree] at eq <;>
        simp [cw,logRowExact,grade,degree,wordPower,Finset.sum_range_succ,logScale,singleZero P std,fourthWordModel,(raw3 P m _ _ _).1,(raw3 P m _ _ _).2.1,(raw3 P m _ _ _).2.2]
    | [a,b,c,d]=>cases a <;> cases b <;> cases c <;> cases d <;> simp [grade,degree] at eq <;>
        simp [cw,logRowExact,grade,degree,wordPower,Finset.sum_range_succ,logScale,singleZero P std,fourthWordModel,raw4,raw2] <;> ring
    | _::_::_::_::_::_=>simp at le
  · rw [if_neg eq];unfold fourthWordModel;split <;> simp_all [grade,degree]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.quartic_word
