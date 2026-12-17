import ShiftedPrecision
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 700000
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

def lowerShape (p:ℕ):Set (Vec p):={x|∀i,x i≤0}
def axis {p:ℕ}(i:Fin p):Vec p:=Pi.single i 1
def jetMark {p:ℕ}(F:Tilt p→ℝ):List (Fin p)→Tilt p→ℝ
  | [],q=>F q
  | i::w,q=>(fderiv ℝ (jetMark F w) q) (0,-axis i)

theorem smooth_mark {p:ℕ}(F:Tilt p→ℝ)(w:List (Fin p)){q:Tilt p}(all:∀n:ℕ,ContDiffAt ℝ n F q)(r:ℕ):
    ContDiffAt ℝ r (jetMark F w) q:=by
  induction w generalizing r with
  | nil => exact all r
  | cons i w ih =>
    change ContDiffAt ℝ r (fun z=>(fderiv ℝ (jetMark F w) z) (0,-axis i)) q
    exact ((ih (r+1)).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem actual_at_shift {p:ℕ}(A J:M p)(inv:J*gram A=1)(z:ℝ)(v:Vec p):
  factorBox A (fun _=>Iic z) v=shiftedEvent (lowerShape p) (J,fun i=>z-v i):=by
  let u:Vec p:=fun i=>z-v i
  let D:Set (Vec p):={x|∀i,x i+v i∈Iic z}
  have md:MeasurableSet D:=MeasurableSet.iInter (fun i=>((measurable_pi_apply i).add_const (v i)) (measurableSet_Iic (a:=z))) |>.congr (by ext;simp [D])
  have pre:(fun x:Vec p=>x+u) ⁻¹' D=lowerShape p:=by ext x;simp [D,lowerShape,u];constructor <;> intro h i <;> linarith [h i]
  have tr(Q:Set (Vec p)):(∫x in (fun x:Vec p=>x+u) ⁻¹' Q,shape J (x+u))=(∫x in Q,shape J x):=
    (measurePreserving_add_right (volume:Measure (Vec p)) u).setIntegral_preimage_emb (Homeomorph.addRight u).measurableEmbedding (shape J) Q
  have up:=tr D;rw [pre] at up
  have dn:=tr Set.univ;simp only [Set.preimage_univ,setIntegral_univ] at dn
  rw [factorBox_asLaw A _ (fun _=>measurableSet_Iic) v]
  change (factorLaw A).real D=_
  rw [factorLaw_boundary _ _ md,PositiveScalar.gaussianBoundary_precision A J inv _ md]
  unfold shiftedEvent;change (∫x in D,shape J x)/(∫x,shape J x)=(∫x in lowerShape p,shape J (x+u))/(∫x,shape J (x+u))
  rw [up,dn]

theorem marks_at_shift {p:ℕ}(A J:M p)(inv:J*gram A=1){l:ℝ}(lp:0<l)(lo:∀x,l*qsize x≤bil J x x)
    (z:ℝ)(w:List (Fin p))(v:Vec p):
   ddWord (factorBox A (fun _=>Iic z)) w v=jetMark (shiftedEvent (lowerShape p)) w (J,fun i=>z-v i):=by
  induction w generalizing v with
  | nil =>exact actual_at_shift A J inv z v
  | cons i w ih =>
    let u:Vec p:=fun k=>z-v k;let K:Entries p:=fun i j=>J i j;let F:=jetMark (shiftedEvent (lowerShape p)) w
    have sf:ContDiffAt ℝ 1 F (K,u):=smooth_mark _ w (fun r=>shifted_smooth J _ u lp lo r) 1
    have du:HasDerivAt (fun t:ℝ=>u+t • (-axis i)) (-axis i) 0:=by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (-axis i)).const_add u
    have line:HasDerivAt (fun t:ℝ=>(K,u+t • (-axis i))) (0,-axis i) 0:=
      (hasDerivAt_const (0:ℝ) K).prodMk du
    have df:HasFDerivAt F (fderiv ℝ F (K,u)) (K,u+(0:ℝ) • (-axis i)):=by simpa using (sf.differentiableAt le_rfl).hasFDerivAt
    have dt:=HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(K,u+t • (-axis i))) 0 df line
    have path(t:ℝ):(fun k=>z-perturb v i t k)=u+t • (-axis i):=by
      ext k;by_cases e:k=i
      · subst k;simp [perturb,axis,u];ring
      · simp [perturb,axis,u,e]
    change deriv _ 0=_
    simp_rw [ih,path]
    exact dt.deriv

/-- Every Gaussian spatial mark, evaluated at an arbitrary threshold vector,
is a smooth function of the full precision matrix and all locations.
The representation is the original nested translation derivative of the
Gaussian probability. -/
theorem true_spatial_marks {p:ℕ}(A:M p){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (z:ℝ)(w:List (Fin p))(v:Vec p)(r:ℕ):
    let J:=(gram A)⁻¹;let Y:Tilt p:=(J,fun i=>z-v i);let F:=jetMark (shiftedEvent (lowerShape p)) w
    ContDiffAt ℝ r F Y ∧ F Y=ddWord (factorBox A (fun _=>Iic z)) w v:=by
  intro J Y F
  obtain ⟨iv,_,lo,_⟩:=covariance_precision_bounds (gram A) (sym_gram A) kp Kp (fun z=>(sp z).1) (fun z=>(sp z).2)
  exact ⟨smooth_mark _ w (fun r=>shifted_smooth J _ Y.2 (inv_pos.mpr Kp) lo r) r,(marks_at_shift A J iv (inv_pos.mpr Kp) lo z w v).symm⟩

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.true_spatial_marks
