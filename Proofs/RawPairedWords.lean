import RawCubicOperator
import RawNativeMarks
open MeasureTheory Finset Real Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient EmpiricalCalibration CubeDensityChart
private theorem atomtest {p}(P:RowLaw p)(f:ℝ×List (Slot p)→ℝ):
  ((cubesTerms P).map f).sum=∑i:CubicLabel p,f (labelThird P i,labelWord i):=by
  simp only [cubes_decomp,List.map_append,List.sum_append,cubicAtomsAction,Fintype.sum_sum_type,Fintype.sum_prod_type,labelThird,labelWord]
  ring
private theorem grades {p}(P:RowLaw p):∀t∈cubesTerms P,grade degree t.2=3:=by
  intro t ht;rw [cubes_decomp] at ht
  have atom{α:Type}[Fintype α](c:α→ℝ)(w:α→List (Slot p))(h:∀i,grade degree (w i)=3)(e:t∈cubicAtoms c w):grade degree t.2=3:=by
    change t∈(univ.toList.map (fun i=>(c i,w i))) at e
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp e;exact h i
  rcases List.mem_append.mp ht with ht|ht
  · rcases List.mem_append.mp ht with ht|ht <;> exact atom _ _ (fun _=>by simp [grade,degree]) ht
  · exact atom _ _ (fun _=>by simp [grade,degree]) ht

private theorem flat_atoms {α β}(L:List α)(g:α→List β)(f:β→ℝ):
    ((L.flatMap g).map f).sum=(L.map (fun a=>((g a).map f).sum)).sum:=by
  induction L with | nil=>simp | cons x t ih=>simp [ih]

/-- Reassembling the two true third-order row tables produces exactly the
ordered word convolution in the fourth-order Edgeworth jet. -/
theorem paired_word_identity {p}(P:RowLaw p)(D:List (Slot p)→ℝ):
    ∑i:CubicLabel p,∑j:CubicLabel p,labelThird P i*labelThird P j*D (labelWord i++labelWord j)=
     boxAction 6 (fun w=>(∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k))*D w):=by
  let T:=cubesTerms P
  have eq(w):wordCoefficient (termMul T T) w=∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k):=by
    rw [productExact];simp only [T,cubes_word]
  have ok(z)(hz:z∈termMul T T):grade degree z.2≤6:=by
    obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hz
    obtain ⟨b,hb,ze⟩:=List.mem_map.mp h
    subst z;simp [grade,List.map_append,List.sum_append] at *
    have g:=grades P a ha;have l:=grades P b hb
    change (List.map degree a.2).sum=3 at g;change (List.map degree b.2).sum=3 at l;omega
  simp_rw [←eq];rw [termsAction _ _ _ ok,termMul,flat_atoms]
  simp only [List.map_map]
  change _=((cubesTerms P).map _).sum
  rw [atomtest];apply sum_congr rfl;intro i _
  rw [atomtest]

  rfl

private theorem finite_germ_word {p}(g F:Params p→ℝ)(w:List (Slot p))(eq:g=ᶠ[𝓝 0]F)(sf:ContDiff ℝ w.length g):
    wordD (w.map basisDir) g 0=evalWord F w 0:=by
  obtain ⟨U,inc,op,h0⟩:=mem_nhds_iff.mp eq
  have e:=GrowingGaussian.derivative_germ op (F:=g) (G:=F) (fun z h=>inc h) w h0
  suffices h:∀z,wordD (w.map basisDir) g z=evalWord g w z from (h 0).trans e
  clear e inc op h0 U
  induction w with
  | nil=>intro z;rfl
  | cons i w ih=>
    intro z
    have eq':wordD (w.map basisDir) g=evalWord g w:=funext (ih (sf.of_le (by simp)))
    change (fderiv ℝ (wordD (w.map basisDir) g) z) (basisDir i)=partialSlot i (evalWord g w) z
    rw [←eq']
    have s:=word_smooth (k:=1) (w.map basisDir) (sf.of_le (by exact_mod_cast (show 1+(w.map basisDir).length≤(i::w).length by simp;omega)))
    have d:HasFDerivAt (wordD (w.map basisDir) g) (fderiv ℝ (wordD (w.map basisDir) g) z) (move z i 0):=by simpa [move] using (s.differentiable le_rfl z).hasFDerivAt
    simpa only [partialSlot,update_move,Function.comp_apply] using (d.comp_hasDerivAt 0 (move_diff z i 0)).deriv.symm

theorem native_paired_words {p}(P:RowLaw p)(A:Mat p)(t:ℝ)(G:Params p→ℝ)(sf:ContDiff ℝ 6 G)
    (eq:G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube t)):
    ∑i:CubicLabel p,∑j:CubicLabel p,labelThird P i*labelThird P j*wordD (labelDir i++labelDir j) G 0=
     boxAction 6 (fun w=>(∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k))*evalWord (gaussianBoundary A (EmpiricalCube.cube t)) w 0):=by
  apply Eq.trans _ (paired_word_identity P _);apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;unfold labelDir;rw [←List.map_append]
  apply congrArg (fun t:ℝ=>labelThird P i*labelThird P j*t)
  apply finite_germ_word _ _ _ eq
  have short(q:CubicLabel p):(labelWord q).length≤3:=by cases q with | inl q=>simp [labelWord] | inr q=>cases q <;> simp [labelWord]
  apply sf.of_le;exact_mod_cast (show (labelWord i++labelWord j).length≤6 by simp only [List.length_append];exact Nat.add_le_add (short i) (short j))

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_paired_words
