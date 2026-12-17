import OrthantMark

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification

def wordEval {p} (z b:Plane p) (w:List (Slot p)) : ℂ :=
  (∏ i,z i^w.count (.inl i))*(∏ i,b i^w.count (.inr i))

theorem wordEval_append {p} (z b:Plane p) (u v:List (Slot p)) :
    wordEval z b (u++v)=wordEval z b u *wordEval z b v := by
  simp [wordEval,List.count_append,pow_add,Finset.prod_mul_distrib];ring
theorem wordEval_smooth {p} (z c:Plane p) (w:List (Slot p)) :
    ContDiff ℂ ∞ (fun src:Plane p=>wordEval z (fun i=>src i-c i/2) w) := by
  unfold wordEval
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact ((contDiff_apply ℂ ℂ i).sub contDiff_const).pow _

theorem partial_const_factor {p} (x:ℂ) (F:Plane p→ℂ) (w:List (Fin p)) (v:Plane p) :
    orderedPartial (fun u=>x*F u) w v = x*orderedPartial F w v := by
  induction w generalizing v with
  | nil=>rfl
  | cons j w ih=>simp only [orderedPartial,ih,deriv_const_mul_field]
theorem mark_const_factor {p} (x:ℂ) (F:Plane p→ℂ) (m:ℕ) (C:∀j,Sym (Fin p) j→ℂ) :
    sourceMarkSum (fun u=>x*F u) m C=x*sourceMarkSum F m C := by
  simp only [sourceMarkSum,partial_const_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro d _
  apply Finset.sum_congr rfl;intro b _;ring

theorem mark_finite_array {p} {ι:Type*} [Fintype ι] (F:ι→Plane p→ℂ)
    (reg:∀i,ContDiff ℂ ∞ (F i)) (m:ℕ) (C:∀j,Sym (Fin p) j→ℂ) :
    sourceMarkSum (fun u=>∑i,F i u) m C=∑i,sourceMarkSum (F i) m C := by
  simp only [sourceMarkSum,partial_fin_sum _ _ (fun i _=>sourceLineRegular_smooth _ (reg i)),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro d _
  rw [Finset.sum_comm]

def realTerms {p} {ι:Type*} [Fintype ι] (v:ι→ℝ) (w:ι→List (Slot p)) : Terms p :=
  Finset.univ.toList.map (fun i=>(v i,w i))

theorem finite_array_orthant {p} {ι:Type*} [Fintype ι] (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p)
    (z:Plane p) (v:ι→ℝ) (w:ι→List (Slot p)) {δ:ℝ≥0} (hδ:0<δ) (h1:(δ:ℝ)<1) {m:ℕ}
    (cap:∀i,(scatterWord (w i)).length≤m) :
    let c:Plane p := fun i=>((s i*t i:ℝ):ℂ)*z i
    orthantJetSymbol A s t (realTerms v w) z = symbolGen A z *
      sourceMarkSum (fun src=>∑i,(v i:ℂ)*wordEval z (fun j=>src j-c j/2) (w i)) m (curvatureMultiCoeff c δ) := by
  intro c
  unfold orthantJetSymbol realTerms
  simp only [List.map_map,Finset.sum_map_toList,Function.comp_apply]
  rw [mark_finite_array _ (fun i=>contDiff_const.mul (wordEval_smooth z c (w i))),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [orthant_word_matches_mark A s t z (w i) hδ h1 (cap i),mark_const_factor]
  unfold wordEval
  rw [mark_const_factor]
  dsimp [c];ring

end SelfNormalized.OperatorCylinder
