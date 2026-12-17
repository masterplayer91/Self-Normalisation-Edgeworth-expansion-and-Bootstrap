import CubicWords
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset GrowingGaussian
open scoped BigOperators Matrix

private def atomsT {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(l:ι→List (Slot p)):Terms p:=
  Finset.univ.toList.map fun i=>(c i,l i)
private theorem atomsAction {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(l:ι→List (Slot p))(f:ℝ×List (Slot p)→ℝ):
    ((atomsT c l).map f).sum=∑i,f (c i,l i):=by simp [atomsT,Finset.sum_map_toList,Function.comp_def]
private theorem atomsCoeff {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(l:ι→List (Slot p))(w:List (Slot p)):
    wordCoefficient (atomsT c l) w=∑i,if l i=w then c i else 0:=atomsAction ..

private def cubes {p}(P:RowLaw p):Terms p:=
  atomsT (fun i:Fin p×Fin p×Fin p=>third P i.1 i.2.1 i.2.2/6) (fun i=>[.inl i.1,.inl i.2.1,.inl i.2.2]) ++
  atomsT (fun i:Fin p×Fin p=>third P i.2 i.2 i.1/2) (fun i=>[.inl i.1,.inr i.2]) ++
  atomsT (fun i:Fin p×Fin p=>third P i.2 i.2 i.1/2) (fun i=>[.inr i.2,.inl i.1])
private theorem atApp {p}(t v:Terms p)(w:List (Slot p)):wordCoefficient (t++v) w=wordCoefficient t w+wordCoefficient v w:=by simp [wordCoefficient]
private theorem cubesMatch {p}(P:RowLaw p)(w:List (Slot p)):wordCoefficient (cubes P) w=cubicWord P w:=by
  simp only [cubes,atApp,atomsCoeff,Fintype.sum_prod_type]
  match w with
  | []=>simp [cubicWord]
  | [x]=>cases x <;> simp [cubicWord]
  | [x,y]=>cases x <;> cases y <;> simp [cubicWord,ite_and,Finset.sum_ite_irrel]
  | [x,y,z]=>cases x <;> cases y <;> cases z <;> simp [cubicWord,ite_and,Finset.sum_ite_irrel]
  | _::_::_::_::_=>simp [cubicWord]

private theorem cubesBound {p} (P:RowLaw p):∀z∈cubes P,grade degree z.2≤3:=by
  intro t ht;simp only [cubes,atomsT,List.mem_append,List.mem_map] at ht
  rcases ht with ((⟨x,_,rfl⟩|⟨x,_,rfl⟩)|⟨x,_,rfl⟩) <;> simp [grade,degree]

/-- Finite list of all singleton, ordered pairs, or triples of slots carrying given coefficients. -/
abbrev cubicAtoms {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(l:ι→List (Slot p)):Terms p:=atomsT c l

/-- Literal grade-three list and its word coefficient, without any test-function specialization. -/
abbrev cubesTerms {p}(P:RowLaw p):Terms p:=cubes P

theorem cubes_word {p}(P:RowLaw p)(w:List (Slot p)):wordCoefficient (cubesTerms P) w=cubicWord P w:=cubesMatch P w

theorem cubes_decomp {p}(P:RowLaw p):cubesTerms P=
  cubicAtoms (fun i:Fin p×Fin p×Fin p=>third P i.1 i.2.1 i.2.2/6) (fun i=>[.inl i.1,.inl i.2.1,.inl i.2.2]) ++
  cubicAtoms (fun i:Fin p×Fin p=>third P i.2 i.2 i.1/2) (fun i=>[.inl i.1,.inr i.2]) ++
  cubicAtoms (fun i:Fin p×Fin p=>third P i.2 i.2 i.1/2) (fun i=>[.inr i.2,.inl i.1]):=rfl

theorem cubicAtomsAction {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(l:ι→List (Slot p))(f:ℝ×List (Slot p)→ℝ):
    ((cubicAtoms c l).map f).sum=∑i,f (c i,l i):=atomsAction c l f

theorem firstAction {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))
    (std:standardRows P){M:ℝ}(m:momentBound P 3 M):
    let E:=fun w=>evalWord (gaussianBoundary A B) w 0
    signedCoefficient P A B 2 1=
       (∑i,∑j,∑k,third P i j k/6*E [.inl i,.inl j,.inl k])+
       (∑i,∑j,third P j j i/2*E [.inl i,.inr j])+
       ∑i,∑j,third P j j i/2*E [.inr j,.inl i]:=by
  intro E
  rw [←actualEdgeAction P A B 2 1 3 (by decide)]
  simp_rw [firstWord P std m,←cubesMatch]
  rw [termsAction _ _ _ (cubesBound P)]
  simp only [cubes,List.map_append,List.sum_append,atomsAction,Fintype.sum_prod_type];rfl

def translationD {p} (A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))(w:List (Fin p)):ℝ:=
    evalWord (gaussianBoundary A B) (w.map Sum.inl) 0

def firstCorrection {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p)):ℝ:=
  (∑i,∑j,∑l, third P i j l*translationD A B [i,j,l])/6-
  (∑j,third P j j j*translationD A B [j])/2-
  (∑j,∑i,∑l,third P j j i*correl P j l*translationD A B [j,i,l])/2

theorem mixedCubicDerivative {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))
    {κ K:ℝ}(hp:0<κ)(hK:0<K)(std:standardRows P)(spec:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)(hB:MeasurableSet B)(i j:Fin p):
    2*evalWord (gaussianBoundary A B) [.inl i,.inr j] 0=
       -(if i=j then translationD A B [j] else 0)-∑l,correl P j l*translationD A B [j,i,l]:=by
  obtain ⟨iv,sy,lower,_,_⟩:=population_precision P A hp hK std spec fac
  have h:=boundary_multiplicity_identity A (A*A.transpose)⁻¹ sy iv (inv_pos.mpr hK) lower hB j [.inl i]
  have r (l:Fin p):(A*A.transpose) j l=correl P j l:=fac _ _
  have pm (l:Fin p):evalWord (gaussianBoundary A B) ([.inl i,.inl l,.inl j]) 0=translationD A B [j,i,l]:=
    boundary_word_perm A _ iv (inv_pos.mpr hK) lower hB
      ((List.Perm.cons (Sum.inl i:Slot p) (List.Perm.swap (Sum.inl j) (Sum.inl l) [])).trans (List.Perm.swap (Sum.inl j) (Sum.inl i) [Sum.inl l]))
  change 2*evalWord (gaussianBoundary A B) [.inl i,.inr j] 0=_ at h
  simp only [List.cons_append,List.nil_append,r,pm,wordMultiplicity,List.nil_append,Sum.inl.injEq,Sum.inl_ne_inr,if_false,add_zero,zero_add,Nat.cast_zero,mul_zero,add_zero] at h
  by_cases e:i=j
  · subst i;simpa [translationD] using h
  · simpa [e] using h

end SelfNormalized.RowCoefficient
