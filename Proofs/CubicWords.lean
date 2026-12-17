import ProjectionWords
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset OperatorCylinder
open scoped BigOperators

def third {p} (P:RowLaw p)(i j k:Fin p):ℝ:=∫x:Vec p,x i*x j*x k ∂(P:Measure _)

theorem cubicMomentBound {p} (P:RowLaw p) {q M:ℝ} (hq:3≤q) (hm:momentBound P q M):momentBound P 3 (1+M):=by
  intro i
  have bd (x:Vec p) : |x i|^(3:ℝ)≤1+|x i|^q := by
    by_cases h:1≤|x i|
    · linarith [rpow_le_rpow_of_exponent_le h hq]
    · linarith [rpow_le_one (abs_nonneg _) (le_of_not_ge h) (by norm_num : (0:ℝ)≤3),rpow_nonneg (abs_nonneg (x i)) q]
  have im : Integrable (fun x:Vec p=>|x i|^(3:ℝ)) (P:Measure _) :=
    ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1).mono'
      (((measurable_pi_apply i).abs.pow_const (3:ℝ)).aestronglyMeasurable)
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)];exact bd x)
  refine ⟨im,?_⟩
  have h:=integral_mono im ((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (hm i).1) bd
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hm i).1,integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h.trans (add_le_add_left (hm i).2 _)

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

private theorem rawTrio {p} (P:RowLaw p)(i j k:Fin p):
    raw P ([.inl i,.inl j,.inl k]:List (Slot p)).get=third P i j k/6:=by
  simp [mixList,raw,feature,third,mul_assoc,Nat.factorial]

private theorem mixedMoment {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(i j:Fin p):
    (∫x:Vec p,x i*(x j^2-1) ∂(P:Measure _))=third P j j i:=by
  have h:=MomentJets.self_agreement P (D:=3) (by decide) m
  have hi:Integrable (fun x:Vec p=>x i) (P:Measure _):=by
    convert (h [i] (by simp)).1 using 1;funext x;simp [MomentJets.raw]
  have ht:Integrable (fun x:Vec p=>x j*x j*x i) (P:Measure _):=by
    convert (h [j,j,i] (by simp)).1 using 1;funext x;simp [MomentJets.raw,mul_assoc]
  have e (x:Vec p):x i*(x j^2-1)=x j*x j*x i-x i:=by ring
  simp_rw [e,integral_sub ht hi,(std i).1,sub_zero,third]

private theorem rawMixLeft {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(i j:Fin p):
    raw P ([.inl i,.inr j]:List (Slot p)).get=third P j j i/2:=by
  simp [mixList,raw,feature,Nat.factorial,mixedMoment _ std m]

private theorem rawMixRight {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(i j:Fin p):
    raw P ([.inr j,.inl i]:List (Slot p)).get=third P j j i/2:=by
  have E (x:Vec p):(x j^2-1)*x i=x i*(x j^2-1):=mul_comm ..
  simp [raw,mixList,feature,Nat.factorial,E,mixedMoment P std m]

def cubicWord {p} (P:RowLaw p): List (Slot p)→ℝ
  | [.inl i,.inl j,.inl k]=>third P i j k/6
  | [.inl i,.inr j] | [.inr j,.inl i]=>third P j j i/2
  | _=>0

private theorem rawAtCubic {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(w:List (Slot p)):
    (if grade degree w=3 then cw P w else 0)=cubicWord P w:=by
  by_cases eq:grade degree w=3
  · rw [if_pos eq]
    have le:w.length≤3:=(lengthLeDegree w).trans eq.le
    match w with
    | []=>simp [grade] at eq
    | [a]=>cases a <;> simp [grade,degree] at eq
    | [a,b]=>cases a <;> cases b <;> simp [grade,degree] at eq <;>
        simp [cw,logRowExact,grade,degree,wordPower,Finset.sum_range_succ,logScale,singleZero P std,cubicWord,rawMixLeft _ std m,rawMixRight _ std m]
    | [a,b,c]=>cases a <;> cases b <;> cases c <;> simp [grade,degree] at eq <;>
        simp [cw,logRowExact,grade,degree,wordPower,Finset.sum_range_succ,logScale,singleZero P std,cubicWord,rawTrio]
    | _::_::_::_::_=>simp at le
  · rw [if_neg eq];unfold cubicWord;split <;> simp_all [grade,degree]

private theorem powerOne {p} (f:List (Slot p)→ℝ)(w:List (Slot p)):
    wordPower f 1 w=if 0<grade degree w then f w else 0:=by
  rw [wordPower,Finset.sum_eq_single w.length]
  · simp [wordPower]
  · intro i hi h
    have hh:i<w.length:=by have:=Finset.mem_range.mp hi;omega
    have nd:w.drop i≠[]:=by simpa using hh
    simp [wordPower,nd]
  · simp

theorem firstWord {p} (P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(w:List (Slot p)):
    wordCoefficient (edgeJet P 2 1) w=cubicWord P w:=by
  rw [edgeJetWord,←rawAtCubic P std m]
  have first:(if grade degree w=1 then wordPower (genuine P 2) 0 w else 0)=0:=by
    cases w with | nil=>simp [grade] | cons a w=>simp [wordPower]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,Nat.factorial_one,Nat.mul_zero,Nat.mul_one,Nat.add_zero,first,powerOne]
  by_cases w3:grade degree w=3 <;> simp [w3,genuine]

end SelfNormalized.RowCoefficient
