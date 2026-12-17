import SignedPhysicalRows
open MeasureTheory Real Metric Set Filter Finset Matrix
open scoped ContDiff Topology BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments

theorem neg_shape {p:ℕ}(H:Mat p)(x:Vec p):shape H (-x)=shape H x:=by
  unfold shape GaussianOrthant.bil;simp

theorem neg_cube_shift {p:ℕ}(H:Entries p)(v:Vec p)(t:ℝ):
    normalized p ((H,-v),t)=normalized p ((H,v),t):=by
  let K:=closedBall (0:Vec p) (1:ℝ)
  have pre:(fun x:Vec p=> -x) ⁻¹' K=K:=by ext x;simp [K,Set.mem_preimage]
  have tr:=(Measure.measurePreserving_neg (volume:Measure (Vec p))).setIntegral_preimage_emb
    ((MeasurableEquiv.neg (Vec p)).measurableEmbedding) (fun y:Vec p=>shape (Matrix.of H) (t • y-v)) K
  change (∫x in (fun x:Vec p=> -x) ⁻¹' K,shape (Matrix.of H) (t • (-x)-v))=_ at tr
  rw [pre] at tr
  have pt(x:Vec p):shape (Matrix.of H) (t • (-x)-v)=shape (Matrix.of H) (t • x- -v):=by
    rw [show t • (-x)-v= -(t • x- -v) by rw [smul_neg];abel,neg_shape]
  simp_rw [pt] at tr
  unfold normalized
  exact congrArg (fun y:ℝ=>t^p*sqrt (Matrix.det H)/standardMass p*y) tr

theorem neg_paths {p:ℕ}(H R L N:Entries p)(x y:Vec p)(t:Plane):
    pathScatter R L N (-t)=pathScatter R L N t ∧ pathShift R L N x y (-t)= -pathShift R L N x y t ∧
    pathPrecision H R L N (-t)=pathPrecision H R L N t:=by
  have s:pathScatter R L N (-t)=pathScatter R L N t:=by funext i j;simp [pathScatter]
  refine ⟨s,?_,?_⟩
  · funext i;simp [pathShift,s,neg_add',neg_div];ring
  · funext i j;simp only [pathPrecision,s]

theorem even_choice {p:ℕ}(A H:Mat p)(k:Fourth p)(g:Paired p)(a:ℝ)
    (x y z z':Vec p)(i j:Bool)(w:Plane):choiceResponse A H k g a x y z z' i j (-w)=choiceResponse A H k g a x y z z' i j w:=by
  let R:Entries p:=A*A.transpose
  let L:=lowerScatter R x i;let N:=lowerScatter R y j
  let X:=if i then x else z;let Y:=if j then y else z'
  obtain ⟨es,ev,eh⟩:=neg_paths H R L N X Y w
  dsimp only [R,L,N,X,Y] at es ev eh
  simp only [choiceResponse,fittedReference,levelForm,rowMonomial,Pi.add_apply,show (-w).1= -w.1 from rfl,show (-w).2= -w.2 from rfl,
    es,ev,eh,show ∀a:ℝ,(-a)^3= -(a^3) by intro a;ring, show ∀a:ℝ,(-a)^4=a^4 by intro a;ring,
    show ∀a:ℝ,(-a)^6=a^6 by intro a;ring,pow_zero,neg_mul_neg,neg_cube_shift]

/-- All odd total row derivatives vanish. The result continues to hold for
a merely measurable test whenever it is even, under the usual total
derivative convention; no symmetry of the data-generating law is used. -/
theorem reflected_coefficient (i j:ℕ)(f:Plane→ℝ)(inv:∀w,f (-w)=f w)(odd:Odd (i+j)):
    rowCoefficient i j f=0:=by
  have V(x:ℝ):partialY j f (x,0)=(-1:ℝ)^j*partialY j f (-x,0):=by
    have eq:(fun t:ℝ=>f (x,t))=fun t=>f (-x,-t):=funext (fun t=>(inv (x,t)).symm)
    change iteratedDeriv j (fun t=>f (x,t)) 0=_
    rw [eq]
    simpa only [neg_zero,smul_eq_mul] using (iteratedDeriv_comp_neg j (fun t=>f (-x,t)) 0)
  let q:=fun t:ℝ=>partialY j f (t,0)
  have eq:q=fun t=>(-1:ℝ)^j*q (-t):=funext V
  have h:iteratedDeriv i q 0=(-1:ℝ)^j*((-1:ℝ)^i*iteratedDeriv i q 0):=by
    conv_lhs=>rw [eq]
    rcases Nat.even_or_odd j with hj|hj
    · simp only [hj.neg_one_pow,one_mul];simpa using iteratedDeriv_comp_neg i q 0
    · simp only [hj.neg_one_pow,neg_one_mul]
      rw [iteratedDeriv_neg,iteratedDeriv_comp_neg];simp
  rw [←mul_assoc,←pow_add,add_comm j i,odd.neg_one_pow,neg_one_mul] at h
  change iteratedDeriv i q 0/_=_;rw [show iteratedDeriv i q 0=0 by linarith,zero_div]

theorem odd_choice {p:ℕ}(A H:Mat p)(k:Fourth p)(g:Paired p)(a:ℝ)
    (x y z z':Vec p)(i j:Bool)(m l:ℕ)(od:Odd (m+l)):
    rowCoefficient m l (choiceResponse A H k g a x y z z' i j)=0:=
  reflected_coefficient _ _ _ (even_choice A H k g a x y z z' i j) od
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.odd_choice
