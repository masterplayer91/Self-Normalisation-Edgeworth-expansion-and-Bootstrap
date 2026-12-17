import FitDirections
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

theorem corrected_base_regular (p r:ℕ){κ K η B W H:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)
    (b:Bool)(j:Fin (p+1))(q:Whole (p+1))(hq:q∈faceCenters (p+1) κ K η B W H):
    ContDiffAt ℝ r (correctedFace b j) q:=by
  rcases q with ⟨⟨⟨S,a⟩,T⟩,m,h⟩
  obtain ⟨⟨⟨_,ha,sy,dg,sp⟩,_⟩,mz,_⟩:=hq
  obtain rfl:m=0:=mz
  change ∀i,S i i=1 at dg
  let R:=Matrix.of S;let A:=factorOf R
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun k l=>sy l k)) kp.le sp)
  have d(i):0<S i i:=by rw [dg];norm_num
  have cc:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [g];ext i k;change S i k=S i k/(sqrt (S i i)*sqrt (S k k));simp [dg]
  exact correct_smooth r A S d cc kp Kp (g ▸ sp) ep eu ha T h b j

theorem zeroCubic {p:ℕ}(s:Entries p×ℝ)(b:Bool):(if b then doubleCubic else quantCubic) (s,0)=0:=by
  cases b <;> simp [doubleCubic,quantCubic,rawCubic,biasCubic,fittedThird]

theorem face_zero_tensor {p:ℕ}(j:Fin p)(q:Entries p×ℝ)(h:ℝ)(b:Bool):
    correctedFace b j ((q,0),(0,h))=fittedThreshold j q:=by
  unfold correctedFace;rw [center_base,zeroCubic];simp [fittedThreshold]

theorem grad_fiber_bound {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (f:E→ℝ)(K:Set E)(kc:IsCompact K)(sm:∀x∈K,ContDiffAt ℝ 2 f x):
    ∃C:ℝ,0≤C ∧ ∀V:Set E,Convex ℝ V → V⊆K → ∀x∈V,∀y∈V,
      ‖fderiv ℝ f y-fderiv ℝ f x‖≤C*‖y-x‖:=by
  let D:=fderiv ℝ f;let H:=fderiv ℝ D
  have c1(x)(hx:x∈K):ContDiffAt ℝ 1 D x:=(sm x hx).fderiv_right (by norm_num)
  have c2(x)(hx:x∈K):ContinuousAt H x:=((c1 x hx).fderiv_right (m:=0) (by norm_num)).continuousAt
  have cc:ContinuousOn (fun x=>‖H x‖) K:=fun x hx=>((continuous_norm (E:=E→L[ℝ] E→L[ℝ]ℝ)).continuousAt.comp (c2 x hx)).continuousWithinAt
  obtain ⟨C,hc⟩:=kc.exists_bound_of_continuousOn cc
  refine ⟨max C 0,le_max_right ..,?_⟩
  intro V v sub x hx y hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(c1 z (sub hz)).differentiableAt le_rfl)
    (fun z hz=>(show ‖H z‖≤C from by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (H z))] using hc z (sub hz)).trans (le_max_left ..)) v hx hy

theorem zero_jac {p:ℕ}(S:Entries p)(a h:ℝ)(R:Entries p)(b:Bool)(j:Fin p)
    (ds:DifferentiableAt ℝ (fittedThreshold j) (S,a))
    (dg:DifferentiableAt ℝ (correctedFace b j) (((S,a),0),(0,h))):
    (fderiv ℝ (correctedFace b j) (((S,a),0),(0,h))) (putEntries R)=(fderiv ℝ (fittedThreshold j) (S,a)) (R,0):=by
  let V:=fun t:ℝ=>S+t • R;let q:=fun t:ℝ=>(((V t,a),(0:Tensor3 p)),((0:Vec p),h))
  have eq0:V 0=S:=by simp [V]
  have q0:q 0=(((S,a),0),(0,h)):=by rw [show q 0=(((V 0,a),0),(0,h)) from rfl,eq0]
  have dV:HasDerivAt V R 0:=by simpa only [V,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const R).const_add S
  have ds1:=dV.prodMk (hasDerivAt_const (0:ℝ) a)
  have dq:HasDerivAt q (putEntries R) 0:=(ds1.prodMk (hasDerivAt_const (0:ℝ) (0:Tensor3 p))).prodMk (hasDerivAt_const _ ((0:Vec p),h))
  have cg:HasFDerivAt (correctedFace b j) (fderiv ℝ (correctedFace b j) (((S,a),0),(0,h))) (q 0):=q0 ▸ dg.hasFDerivAt
  have cs:HasFDerivAt (fittedThreshold j) (fderiv ℝ (fittedThreshold j) (S,a)) (V 0,a):=by rw [eq0];exact ds.hasFDerivAt
  have pg:=HasFDerivAt.comp_hasDerivAt (f:=q) 0 cg dq
  have ps:=HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(V t,a)) 0 cs ds1
  have e(t:ℝ):correctedFace b j (q t)=fittedThreshold j (V t,a):=face_zero_tensor j _ _ b
  change HasDerivAt (fun t=>correctedFace b j (q t)) _ 0 at pg
  simp_rw [e] at pg
  exact pg.unique ps

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.zero_jac
