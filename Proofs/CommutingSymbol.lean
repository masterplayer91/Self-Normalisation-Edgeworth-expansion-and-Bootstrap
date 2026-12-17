import WordEvaluation

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification

attribute [local instance] slotLawful

theorem wordEval_letters {p} (z b:Plane p) (w:List (Slot p)) :
    wordEval z b w=(w.map (Sum.elim z b)).prod := by
  induction w with
  | nil=>simp [wordEval]
  | cons j w ih=>
    rw [show j::w=[j]++w from rfl,wordEval_append,ih]
    cases j <;> simp only [wordEval_single_left,wordEval_single_right,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Sum.elim_inl,Sum.elim_inr]

private theorem sum_get {α β:Type*} [AddCommMonoid β] (l:List α) (f:α→β):
    (l.map f).sum=∑ i:Fin l.length,f (l.get i) := by
  rw [←List.sum_ofFn]
  change (l.map f).sum=(List.ofFn (f ∘ l.get)).sum
  rw [←List.map_ofFn,List.ofFn_get]

theorem array_symbol_evaluation {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p)
    (z:Plane p) (C:Terms p) {δ:ℝ≥0} (hδ:0<δ) (h1:(δ:ℝ)<1) {m:ℕ} (cap:∀e∈C,(scatterWord e.2).length≤m) :
    let c:Plane p := fun i=>((s i*t i:ℝ):ℂ)*z i
    orthantJetSymbol A s t C z = symbolGen A z *
      sourceMarkSum (fun src=>termsAt (Sum.elim z (fun j=>src j-c j/2)) C) m (curvatureMultiCoeff c δ) := by
  intro c
  let v:=fun i:Fin C.length=>(C.get i).1
  let w:=fun i:Fin C.length=>(C.get i).2
  have e:=finite_array_orthant A s t z v w hδ h1 (fun i=>cap _ (List.get_mem ..))
  have left:orthantJetSymbol A s t C z=orthantJetSymbol A s t (realTerms v w) z := by
    unfold orthantJetSymbol
    rw [sum_get C]
    simp only [realTerms,List.map_map,Finset.sum_map_toList,Function.comp_apply]
    rfl
  rw [left,e];congr 2
  funext src;unfold termsAt;rw [sum_get C]
  apply Finset.sum_congr rfl;intro i _;rw [wordEval_letters]

/-- Any two real word arrays with the same ordinary commuting polynomial
give the same Gaussian orthant symbol, even with repeated, interleaved
numerator/scatter slots. -/
theorem symbol_congr_polynomial {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p)
    (C D:Terms p) (poly:∀ y:Slot p→ℂ,termsAt y C=termsAt y D) (z:Plane p) :
    orthantJetSymbol A s t C z=orthantJetSymbol A s t D z := by
  let L:Terms p:=C++D
  let m:ℕ:=(L.map fun e=>(scatterWord e.2).length).sum
  have cap (e:ℝ×List (Slot p)) (he:e∈L):(scatterWord e.2).length≤m :=
    List.le_sum_of_mem (List.mem_map_of_mem (f:=fun e:ℝ×List (Slot p)=>(scatterWord e.2).length) he)
  let r:ℝ≥0:=1/2
  rw [array_symbol_evaluation A s t z C (δ:=r) (by norm_num [r]) (by norm_num [r]) (fun e he=>cap e (List.mem_append_left _ he)),
      array_symbol_evaluation A s t z D (δ:=r) (by norm_num [r]) (by norm_num [r]) (fun e he=>cap e (List.mem_append_right _ he))]
  simp_rw [poly]

/-- Equality of the commuting word polynomials implies equality on the
actual tested orthant of the signed, differentiated Gaussian laws. -/
theorem orthant_action_congr {p} (A H:Matrix (Fin p) (Fin p) ℝ) (inv:H*(A*A.transpose)=1)
    {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    (J:Finset (Fin p)) (s t:Vec p) (sg:∀i,s i*s i=1)
    (C D:Terms p) (poly:∀ y:Slot p→ℂ,termsAt y C=termsAt y D) :
      (C.map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet J s t)) e.2 0)).sum =
      (D.map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet J s t)) e.2 0)).sum := by
  obtain ⟨f,mf,fi,fc,ft⟩:=nonlinear_jet_contour A H inv hl lo J s t sg C
  obtain ⟨g,mg,gi,gc,gt⟩:=nonlinear_jet_contour A H inv hl lo J s t sg D
  rw [fc,gc]
  have face:MeasurableSet (faceSet J s t):=by
    simp only [faceSet,Set.setOf_forall]
    exact (isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).measurableSet
  apply SignedProjection.projected_mass_unique volume volume f g id id mf mg fi gi measurable_id measurable_id _ (faceSet J s t) face
  intro u
  let z:Plane p:=fun i=>(u i:ℂ)*Complex.I
  have wave (x:Vec p): SignedProjection.wave u x=Complex.exp (complexPair z x) := by
    unfold SignedProjection.wave SignedProjection.pair complexPair z
    congr 1
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;ring
  simp only [id_eq,wave,(ft z).2,(gt z).2,symbol_congr_polynomial A s t C D poly z]
end SelfNormalized.OperatorCylinder
