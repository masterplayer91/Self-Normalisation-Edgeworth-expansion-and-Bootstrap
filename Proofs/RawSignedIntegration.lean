import RawPairedExpectation
import RawPairedWords
import RawQuarticWordPrice
open MeasureTheory Finset Real Set Filter Matrix
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient CubeDensityChart EmpiricalCalibration CubeTensorMoments

def single4 {p}(P:RowLaw p)(A:Mat p)(t:ℝ):=boxAction 6 (fun w=>if grade degree w=4 then cw P w*evalWord (gaussianBoundary A (EmpiricalCube.cube t)) w 0 else 0)
def paired33 {p}(P:RowLaw p)(A:Mat p)(t:ℝ):=boxAction 6 (fun w=>(∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k))*evalWord (gaussianBoundary A (EmpiricalCube.cube t)) w 0)
def retainedX {p}(A:Mat p)(b:Bool)(z:Vec p×Vec p):Vec p:=if b then z.1 else A.mulVec z.2
def retainedS {p}(b:Bool)(z:Vec p×Vec p):Vec p:=if b then fun i=>z.1 i^2 else 1
def pairedPlane {p}(A:Mat p)(t c:ℝ)(a b:Bool)(z:(Vec p×Vec p)×(Vec p×Vec p)):RowPlane→ℝ:=
    rawRemainingMass A t c (retainedX A a z.1) (retainedS a z.1) (retainedX A b z.2) (retainedS b z.2)
def singlePlane {p}(A:Mat p)(t c:ℝ)(b:Bool)(z:Vec p×Vec p):RowPlane→ℝ:=
    rawRemainingMass A t c (retainedX A b z) (retainedS b z) 0 0

theorem raw_second_split {p}(P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(A:Mat p)(t:ℝ):
    single4 P A t+paired33 P A t/2=signedCoefficient P A (EmpiricalCube.cube t) 4 2:=by
  rw [←actualEdgeAction P A (EmpiricalCube.cube t) 4 2 6 (by decide)]
  let D:=fun w=>evalWord (gaussianBoundary A (EmpiricalCube.cube t)) w 0
  let prod:=fun w:List (Slot p)=>∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k)
  have e(w):wordCoefficient (edgeJet P 4 2) w*D w=(if grade degree w=4 then cw P w*D w else 0)+(1/2)*(prod w*D w):=by
    rw [second_word_quartic_cubic P std m];unfold prod;split <;> ring
  change _=boxAction 6 (fun w=>wordCoefficient (edgeJet P 4 2) w*D w)
  simp_rw [e];rw [boxActionAdd,boxActionSmul];change single4 P A t+_/2=single4 P A t+(1/2)*paired33 P A t;ring

private theorem mixed_label {p}(P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(A:Mat p)(b:Bool)(i:CubicLabel p):
    let μ:Measure (Vec p×Vec p):=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    let L:=fun z=>labelValue (retainedX A b z) (retainedS b z) i
    Integrable L μ ∧ (∫z,L z ∂μ)=(if b then labelThird P i else 0):=by
  intro μ L;letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  cases b
  · have h:=reference_label A i
    have pp:MeasurePreserving Prod.snd μ (Occupancy.gaussianColumn p):=⟨measurable_snd,by simp [μ]⟩
    have eq:L=(fun x=>labelValue (A.mulVec x) 1 i)∘Prod.snd:=rfl
    rw [eq];refine ⟨(pp.integrable_comp h.1.aestronglyMeasurable).2 h.1,?_⟩
    apply Eq.trans _ h.2; simpa [μ,Function.comp_def] using (integral_fun_snd (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun x=>labelValue (A.mulVec x) 1 i))
  · have h:=observed_label P mom i
    have pp:MeasurePreserving Prod.fst μ (P:Measure (Vec p)):=⟨measurable_fst,by simp [μ]⟩
    have eq:L=(fun x:Vec p=>labelValue x (fun k=>x k^2) i)∘Prod.fst:=rfl
    rw [eq];refine ⟨(pp.integrable_comp h.1.aestronglyMeasurable).2 h.1,?_⟩
    apply Eq.trans _ h.2; simpa [μ,Function.comp_def] using (integral_fun_fst (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun x:Vec p=>labelValue x (fun j=>x j^2) i))

private theorem retainedS_pos {p}(b:Bool)(z:Vec p×Vec p)(i:Fin p):0≤retainedS b z i:=by cases b <;> simp [retainedS,sq_nonneg]

theorem native_price_integrable {p}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t){c:ℝ}(cp:0<c):
    let μ:Measure (Vec p×Vec p):=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    (∀b,Integrable (fun z=>rowCoefficient 4 0 (singlePlane A t c b z)) μ) ∧
    ∀a b,Integrable (fun z=>rowCoefficient 3 3 (pairedPlane A t c a b z)) (μ.prod μ):=by
  intro μ;letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨G,sg,ag,jets⟩:=omitted_true_jets A H iv dh tp
  constructor
  · intro b
    have f(z):rowCoefficient 4 0 (singlePlane A t c b z)=c⁻¹^4*quarticOp (rowU (retainedX A b z)) (rowV (retainedS b z)) G 0:=
      (jets cp _ _ 0 0 (retainedS_pos b z) (by simp)).1
    simp_rw [f];apply Integrable.const_mul
    cases b
    · have R:MeasurePreserving Prod.snd μ (Occupancy.gaussianColumn p):=⟨measurable_snd,by simp [μ]⟩
      have h:=(ref_quartic_full A H iv dh tp G (sg.of_le (by decide)) ag).1
      exact (R.integrable_comp h.aestronglyMeasurable).mpr h
    · have R:MeasurePreserving Prod.fst μ (P:Measure (Vec p)):=⟨measurable_fst,by simp [μ]⟩
      have h:=(observed_quartic_full P mom A H iv dh tp G (sg.of_le (by decide)) ag).1
      exact (R.integrable_comp h.aestronglyMeasurable).mpr h
  · intro a b
    have f(z):rowCoefficient 3 3 (pairedPlane A t c a b z)=c⁻¹^6*
       cubicOp (rowU (retainedX A a z.1)) (rowV (retainedS a z.1)) (cubicOp (rowU (retainedX A b z.2)) (rowV (retainedS b z.2)) G) 0:=
      (jets cp _ _ _ _ (retainedS_pos a z.1) (retainedS_pos b z.2)).2
    simp_rw [f,cubic_square_native G sg]
    apply Integrable.const_mul
    apply integrable_finset_sum;intro i _;apply integrable_finset_sum;intro j _
    exact (((mixed_label P mom A a i).1).mul_prod ((mixed_label P mom A b j).1)).mul_const _

/-- Both genuine signed retained Gaussian response integrals are computed simultaneously.
All Gaussian branches of the paired cubic row vanish. The two surviving ordered terms
sum, with their factorial 1/2, to the manuscript's actual Edgeworth correction. -/
theorem retained_canonical_prices {p}[NeZero p](P:RowLaw p){M L:ℝ}(mom:momentBound P 6 M)(mom4:momentBound P 4 L)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(std:standardRows P)(sp:spectralBounds P κ K)(fac:A*A.transpose=correl P):
    let μ:Measure (Vec p×Vec p):=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    single4 P A t+paired33 P A t/2=signedCoefficient P A (EmpiricalCube.cube t) 4 2 ∧
    ∀c:ℝ,0<c→
    ((∫z,rowCoefficient 4 0 (singlePlane A t c true z) ∂μ)-(∫z,rowCoefficient 4 0 (singlePlane A t c false z) ∂μ)=c⁻¹^4*single4 P A t) ∧
    ∀a b:Bool,(∫z,rowCoefficient 3 3 (pairedPlane A t c a b z) ∂μ.prod μ)=
        (if a && b then c⁻¹^6*paired33 P A t else 0):=by
  intro μ;letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨G,sg,ag,jets⟩:=omitted_true_jets A H iv dh tp
  refine ⟨raw_second_split P std (cubicMomentBound P (by norm_num) mom4) A t,?_⟩
  intro c cp
  have f(b:Bool)(z):rowCoefficient 4 0 (singlePlane A t c b z)=c⁻¹^4*quarticOp (rowU (retainedX A b z)) (rowV (retainedS b z)) G 0:=
    (jets cp _ _ 0 0 (retainedS_pos b z) (by simp)).1
  constructor
  · simp_rw [f,integral_const_mul];rw [←mul_sub];apply congrArg (c⁻¹^4*·)
    have a:(∫z,quarticOp (rowU (retainedX A true z)) (rowV (retainedS true z)) G 0 ∂μ)=(∫x:Vec p,quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0 ∂(P:Measure _)):=
      by simpa [μ,retainedX,retainedS] using (integral_fun_fst (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun x:Vec p=>quarticOp (rowU x) (rowV (fun i=>x i^2)) G 0))
    have b:(∫z,quarticOp (rowU (retainedX A false z)) (rowV (retainedS false z)) G 0 ∂μ)=(∫x:Vec p,quarticOp (rowU (A.mulVec x)) (rowV (1:Vec p)) G 0 ∂Occupancy.gaussianColumn p):=
      by simpa [μ,retainedX,retainedS] using (integral_fun_snd (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun x:Vec p=>quarticOp (rowU (A.mulVec x)) (rowV (1:Vec p)) G 0))
    rw [a,b];exact native_signed_quartic P mom mom4 A H iv dh tp G (sg.of_le (by decide)) ag kp Kp std sp fac
  · intro a b
    have pa(z):rowCoefficient 3 3 (pairedPlane A t c a b z)=c⁻¹^6*
       cubicOp (rowU (retainedX A a z.1)) (rowV (retainedS a z.1)) (cubicOp (rowU (retainedX A b z.2)) (rowV (retainedS b z.2)) G) 0:=
      (jets cp _ _ _ _ (retainedS_pos a z.1) (retainedS_pos b z.2)).2
    simp_rw [pa,integral_const_mul]
    rw [cubic_second_expectation μ μ (retainedX A a) (retainedS a) (retainedX A b) (retainedS b)
      (fun i=>(mixed_label P mom A a i).1) (fun i=>(mixed_label P mom A b i).1) sg]
    have mx (j:Bool)(i:CubicLabel p):(∫z,labelValue (retainedX A j z) (retainedS j z) i ∂μ)=(if j then labelThird P i else 0):=(mixed_label P mom A j i).2
    simp only [mx]
    cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,Finset.sum_const_zero,Bool.false_and,Bool.true_and]
    exact congrArg (c⁻¹^6*·) (native_paired_words P A t G sg ag)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.retained_canonical_prices
