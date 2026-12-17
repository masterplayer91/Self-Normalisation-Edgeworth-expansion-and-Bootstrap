import FixedCubic
import ProjectedContour
import GaussianSubtraction
import CubicAction
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection RowCoefficient OperatorCylinder ProjectionDisk GaussianSymbols
attribute [local instance] OperatorCylinder.slotLawful

private theorem unit_deriv (c:ℂ):deriv (unitMark c) 0= -c/2:=by
  have h:HasDerivAt (fun z:ℂ=>1+z) 1 0:=(hasDerivAt_id' 0).const_add _
  have e:=h.cpow_const (c:=(2:ℂ)⁻¹) (by simp)
  have d:=((e.sub_const 1).const_mul (-c)).cexp
  change deriv (fun z:ℂ=>Complex.exp (-c*((1+z)^((2:ℂ)⁻¹)-1))) 0=_
  simpa [div_eq_mul_inv] using d.deriv

/-- Only the first derivative of the scatter phase occurs in a cubic cumulant word. -/
theorem affine_cubic_word {p} (A:Matrix (Fin p) (Fin p) ℝ) (c z:Plane p) (w:List (Slot p))
    (cap:∀i,w.count (.inr i)≤1):
    cWord (fun v=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
      exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) w 0 =
       symbolGen A z * (w.map (Sum.elim z (fun i=> -c i/2))).prod :=by
  let f : Slot p→ℂ→ℂ := Sum.elim (fun i u=>Complex.exp (z i*u)) (fun i=>unitMark (c i))
  have rep : (fun v:Params p=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*
      exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) =
      (fun v=>symbolGen A z*∏i,f i (v i:ℂ)) := by
    funext v;rw [Fintype.prod_sum_type,exactMark_separate,Complex.exp_sum];dsimp [f];ring
  have hf (i:Slot p) (u:ℂ) (hu:‖u‖<1):AnalyticAt ℂ (f i) u := by
    cases i with
    | inl i=>exact (show Differentiable ℂ (f (.inl i)) by dsimp [f];fun_prop).analyticAt _
    | inr i=>exact unitMark_hol _ _ hu
  rw [rep,separated_cWord f hf (symbolGen A z) w 0 (by simp),←wordEval_letters,wordEval]
  simp only [Fintype.prod_sum_type,Pi.zero_apply,Complex.ofReal_zero,f,Sum.elim_inl,Sum.elim_inr,
    exp_linear_iterate,mul_zero,Complex.exp_zero,mul_one]
  congr 2
  apply Finset.prod_congr rfl;intro i _
  have d:=cap i
  rcases (show w.count (.inr i)=0 ∨ w.count (.inr i)=1 by omega) with e|e
  · simp [e,unitMark]
  · simp [e,iteratedDeriv_succ,unit_deriv]

private theorem atom_complex {p}{ι:Type*}[Fintype ι](c:ι→ℝ)(w:ι→List (Slot p))(f:ℝ×List (Slot p)→ℂ):
    ((cubicAtoms c w).map f).sum=∑i,f (c i,w i):=by
  change ((Finset.univ.toList.map (fun i=>(c i,w i))).map f).sum=_
  simp only [List.map_map,Finset.sum_map_toList,Function.comp_apply]

theorem first_symbol {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (t:Vec p) (z:Plane p)
    (std:standardRows P) {q M:ℝ} (q3:3≤q) (mom:momentBound P q M) :
    orthantJetSymbol A (1:Vec p) t (edgeJet P 2 1) z=symbolGen A z*firstTerm P Finset.univ t z :=by
  have e:=symbol_congr_polynomial A (1:Vec p) t (edgeJet P 2 1) (cubesTerms P)
    (fun y=>termsAt_ext _ _ y (fun w=>(firstWord P std (cubicMomentBound P q3 mom) w).trans (cubes_word P w).symm)) z
  rw [e,cubes_decomp,orthantJetSymbol];simp only [List.map_append,List.sum_append,atom_complex,Fintype.sum_prod_type,Pi.one_apply,one_mul]
  let c:=fun j=>(t j:ℂ)*z j
  let W:=fun w:List (Slot p)=>cWord (fun v=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) w 0
  have triple (i j l:Fin p):W [.inl i,.inl j,.inl l]=symbolGen A z*(z i*z j*z l):=by
    rw [show W [.inl i,.inl j,.inl l]=_ from affine_cubic_word A c z _ (by intro a;simp [List.count_cons,beq_iff_eq])]
    simp [mul_assoc]
  have mix1 (i j:Fin p):W [.inl i,.inr j]=symbolGen A z*(z i*(-c j/2)):=by
    rw [show W [.inl i,.inr j]=_ from affine_cubic_word A c z _ (by intro a;by_cases e:j=a <;> simp [List.count_cons,beq_iff_eq,e])]
    simp
  have mix2 (i j:Fin p):W [.inr j,.inl i]=symbolGen A z*(z i*(-c j/2)):=by
    rw [show W [.inr j,.inl i]=_ from affine_cubic_word A c z _ (by intro a;by_cases e:j=a <;> simp [List.count_cons,beq_iff_eq,e])]
    simp [mul_comm]
  have mu (i j:Fin p):third P j j i=third P i j j:=by unfold third;congr 1;funext x;ring
  change (∑i,∑j,∑k,((third P i j k/6:ℝ):ℂ)*W [.inl i,.inl j,.inl k])+
    (∑i,∑j,((third P j j i/2:ℝ):ℂ)*W [.inl i,.inr j])+
    (∑i,∑j,((third P j j i/2:ℝ):ℂ)*W [.inr j,.inl i])=_
  simp_rw [triple,mix1,mix2,mu]
  dsimp only [firstTerm,c]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  rw [add_assoc,sub_eq_add_neg,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro k _;ring
  · apply Finset.sum_congr rfl;intro i _;rw [←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
end SelfNormalized.FixedDimension
