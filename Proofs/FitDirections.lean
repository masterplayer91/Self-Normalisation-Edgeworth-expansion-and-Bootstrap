import CenterDirections
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder
theorem fiber_smooth {p:ℕ}(r:ℕ)(A:M (p+1))(S:Entries (p+1))(d:∀i,0<S i i)
    (g:gram A=Matrix.of (CubeDensityChart.corrEntries S)){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))(T:Tensor3 (p+1))(double:Bool)(j:Fin (p+1)):
    ContDiffAt ℝ r (fiber_eval double j S) ((S,a),T):=by
  have rank:=((scatterRadius_smooth (r+1) (by omega) A S d g kp Kp sp ep eu ha).1.of_le (by simp):ContDiffAt ℝ r upperScatterRadius (S,a))
  have rank':ContDiffAt ℝ r (fun q:FitState (p+1)=>upperScatterRadius q.1) ((S,a),T):=
    ContDiffAt.comp (g:=upperScatterRadius) (f:=Prod.fst) _ rank contDiffAt_fst
  obtain ⟨_,q,_,b⟩:=cubic_coefficients_smooth r A S d g kp Kp sp ep eu ha T
  have c:ContDiffAt ℝ r (if double then doubleCubic else quantCubic) ((S,a),T):=by cases double <;> assumption
  exact contDiffAt_const.mul (rank'.add c)

theorem mean_deriv_eq_tensor {p:ℕ}(double:Bool)(j:Fin p)(S:Entries p)(a h:ℝ)(T:Tensor3 p)(v:Vec p)
    (df:DifferentiableAt ℝ (fiber_eval double j S) ((S,a),T))
    (dg:DifferentiableAt ℝ (correctedFace double j) (((S,a),T),(0,h))):
    let D:=fderiv ℝ (correctedFace double j) (((S,a),T),(0,h))
    D (putMean v)=D (putTensor ((-h) • meanTangent S v)):=by
  intro D
  let F:=fiber_eval double j S;let G:=correctedFace double j;let q:Whole p:=(((S,a),T),(0,h))
  let Z:=(-h) • meanTangent S v
  let dm:=fun t:ℝ=>(((S,a),T),(t • v,h))
  let dt:=fun t:ℝ=>(((S,a),T+t • Z),((0:Vec p),h))
  have m0:dm 0=q:=by simp [dm,q]
  have t0:dt 0=q:=by simp [dt,q]
  have ml:HasDerivAt dm (putMean v) 0:=(hasDerivAt_const (0:ℝ) ((S,a),T)).prodMk
    ((show HasDerivAt (fun t:ℝ=>t • v) v 0 by simpa using (hasDerivAt_id (0:ℝ)).smul_const v).prodMk (hasDerivAt_const _ h))
  have tl:HasDerivAt dt (putTensor Z) 0:=((hasDerivAt_const (0:ℝ) (S,a)).prodMk
    (show HasDerivAt (fun t:ℝ=>T+t • Z) Z 0 by simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add T)).prodMk (hasDerivAt_const _ ((0:Vec p),h))
  have dgm:HasFDerivAt G D (dm 0):=by rw [m0];exact dg.hasFDerivAt
  have dgt:HasFDerivAt G D (dt 0):=by rw [t0];exact dg.hasFDerivAt
  have md:HasDerivAt (fun t=>G (dm t)) (D (putMean v)) 0:=
    HasFDerivAt.comp_hasDerivAt (f:=dm) 0 dgm ml
  have td:HasDerivAt (fun t=>G (dt t)) (D (putTensor Z)) 0:=
    HasFDerivAt.comp_hasDerivAt (f:=dt) 0 dgt tl
  have cp:=mean_center_deriv S a h T v
  have cm:HasFDerivAt F (fderiv ℝ F ((S,a),T)) (centerState (dm 0)):=by rw [m0,show centerState q=((S,a),T) from center_base _ _ _];exact df.hasFDerivAt
  have m':HasDerivAt (fun t=>G (dm t)) ((fderiv ℝ F ((S,a),T)) (0,Z)) 0:=
    HasFDerivAt.comp_hasDerivAt (f:=fun t=>centerState (dm t)) 0 cm cp
  have ct:HasDerivAt (fun t=>centerState (dt t)) (0,Z) 0:=by
    have e(t:ℝ):centerState (dt t)=((S,a),T+t • Z):=center_base _ _ _
    simp_rw [e]
    exact (hasDerivAt_const _ _).prodMk (by simpa using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add T)
  have ct0:HasFDerivAt F (fderiv ℝ F ((S,a),T)) (centerState (dt 0)):=by rw [t0,show centerState q=((S,a),T) from center_base _ _ _];exact df.hasFDerivAt
  have t':HasDerivAt (fun t=>G (dt t)) ((fderiv ℝ F ((S,a),T)) (0,Z)) 0:=
    HasFDerivAt.comp_hasDerivAt (f:=fun t=>centerState (dt t)) 0 ct0 ct
  exact (md.unique m').trans (td.unique t').symm

theorem uniform_mean_derivative (p:ℕ){κ K η B W H:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(double:Bool)(j:Fin (p+1)):
  ∃C:ℝ,0≤C ∧ ∀(S:Entries (p+1))(a h:ℝ)(T:Tensor3 (p+1)),
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ K η B W H → ∀v:Vec (p+1), |(fderiv ℝ (correctedFace double j) q) (putMean v)|≤C*|h| *‖v‖:=by
  obtain ⟨_,C,_,c0,m⟩:=corrected_taylor (W:=W) (H:=H) (B:=B) p kp Kp ep eu double j
  refine ⟨3*C*max B 0,by positivity,?_⟩
  intro S a h T q hq v
  have saved:=hq
  obtain ⟨⟨⟨cap,ac,sy,unit,sp⟩,_⟩,_,_⟩:=saved
  change ∀i,S i i=1 at unit
  let R:=Matrix.of S;let A:=factorOf R
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun k l=>sy l k)) kp.le sp)
  have d(i):0<S i i:=by rw [unit];norm_num
  have co:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [g];ext i k;change S i k=S i k/(sqrt (S i i)*sqrt (S k k));simp [unit]
  have ss:spectrum (gram A) κ K:=g ▸ sp
  let D:=fderiv ℝ (correctedFace double j) q
  have iden:=mean_deriv_eq_tensor double j S a h T v ((fiber_smooth 1 A S d co kp Kp ss ep eu ac T double j).differentiableAt le_rfl)
     ((correct_smooth 1 A S d co kp Kp ss ep eu ac T h double j).differentiableAt le_rfl)
  change |D (putMean v)|≤_
  change D (putMean v)=D (putTensor ((-h) • meanTangent S v)) at iden
  have zn(Z:Tensor3 (p+1)):‖putTensor Z‖=‖Z‖:=by simp [putTensor,Prod.norm_def,max_eq_left,max_eq_right]
  have sh:‖S‖≤max B 0:=(norm_fst_le (S,a)).trans (cap.trans (le_max_left ..))
  rw [iden,←Real.norm_eq_abs]
  apply (D.le_opNorm _).trans
  have bound:‖D‖≤C:=(m q hq).1
  rw [zn,norm_smul,Real.norm_eq_abs,abs_neg]
  calc _≤C*(|h| *(3*‖S‖*‖v‖)):=mul_le_mul bound (mul_le_mul_of_nonneg_left (mt_bound S v) (abs_nonneg h)) (by positivity) c0
       _≤C*(|h| *(3*max B 0*‖v‖)):=by gcongr
       _=_:=by ring

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.uniform_mean_derivative
