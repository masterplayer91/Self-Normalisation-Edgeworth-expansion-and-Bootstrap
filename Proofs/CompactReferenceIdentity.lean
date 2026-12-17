import MarkedLevelIdentity
import CalibratedBaseline
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxRecDepth 2000
set_option maxHeartbeats 430000

theorem path_bilinear_smooth {p r:ℕ}(R:Entries p)(k:Fourth p)(g:Paired p)(v:PairRow p)
    (ks:∀c,ContDiff ℝ r (fun S=>k S c))(gs:∀c d,ContDiff ℝ r (fun S=>g S c d)):
    let S:=pathScatter R v.1.2.1 v.2.2.1
    ContDiff ℝ r S ∧ (∀u:Tensor p 4,ContDiff ℝ r (fun w=>lin (k (S w)) u)) ∧
    (∀u t:Tensor p 3,ContDiff ℝ r (fun w=>CubeTensorMoments.bil (g (S w)) u t)):=by
  intro S
  have ss:ContDiff ℝ r S:=by
    apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
    exact (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_const)).add ((contDiff_snd.pow 2).mul contDiff_const)
  exact ⟨ss,fun _=>ContDiff.sum (fun c _=>((ks c).comp ss).mul contDiff_const),
    fun _ _=>ContDiff.sum (fun c _=>ContDiff.sum (fun d _=>(((gs c d).comp ss).mul contDiff_const).mul contDiff_const))⟩

theorem pair_level_base {p:ℕ}(R:Entries p)(k:Fourth p)(g:Paired p)(v:PairRow p):pairLevel R k g v 0=0:=by
  simp [pairLevel,levelForm,rowMonomial]

theorem zero_reference_germ {p:ℕ}(j:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v:PairRow p)(qs:Continuous q)(ks:∀c,ContDiff ℝ 6 (fun S=>k S c))(gs:∀c d,ContDiff ℝ 6 (fun S=>g S c d))
    (qp:0<q (R,a))(qc:q (R,a)<C)(ge:q=ᶠ[𝓝 (R,a)] scatterRadius p):
    let S:=pathScatter R v.1.2.1 v.2.2.1
    let F:=fittedReference p (pathPrecision H R v.1.2.1 v.2.2.1) (pathShift R v.1.2.1 v.2.2.1 v.1.1 v.2.1) S a
    (fun w:RowPlane=>referenceOrdinate j R H q a C k0 k g (((0,v),w.1),w.2))=ᶠ[𝓝 0](fun w=>F (w,pairLevel R k g v w)):=by
  intro S F
  obtain ⟨ss,ls,bs⟩:=path_bilinear_smooth R k g v ks gs
  have lu:ContDiff ℝ 6 (pairLevel R k g v):=level_smooth 6 _ _ _ _ _ (ls _) (ls _) (bs _ _) ((bs _ _).add (bs _ _)) (bs _ _)
  let A:=fun w:RowPlane=>(S w,a+pairLevel R k g v w)
  have Ac:Continuous A:=ss.continuous.prodMk (continuous_const.add lu.continuous)
  have s0:S 0=R:=by funext i l;simp [S,pathScatter]
  have A0:A 0=(R,a):=by simp only [A,s0,pair_level_base,add_zero]
  have tr:Tendsto A (𝓝 0) (𝓝 (R,a)):=by simpa only [A0] using (Ac.continuousAt (x:=0)).tendsto
  have valid:=tr.eventually (qs.continuousAt.eventually (Ioo_mem_nhds qp qc))
  filter_upwards [tr.eventually ge,valid] with w eq b
  have rv:=raw_level_at_zero j R H q a k g v w
  have e:min C (rawRadius q a k g (totalMark j R (((0,v),w.1),w.2)).2.1 (totalMark j R (((0,v),w.1),w.2)).2.2.1
    (totalMark j R (((0,v),w.1),w.2)).2.2.2)=q (A w):=by rw [rv];exact min_eq_right b.2.le
  have pp:0<min C _:=e ▸ b.1
  have val:=zero_ordinate_eq j R H q a C k0 k g v w pp
  rw [e,eq,(path_at_zero j R H v w).2.1,(path_at_zero j R H v w).2.2] at val
  exact val

def fittedContrast {p:ℕ}(j:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(w:PathDomain p):ℝ:=
  referenceOrdinate j R H q a C k0 k g w-referenceOrdinate j R H q a C (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) w

theorem true_zero_coefficients {p:ℕ}(j:ℝ)(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)(dg:∀i,(A*A.transpose) i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qs:Continuous q)(ks:∀c,ContDiff ℝ 6 (fun S=>k S c))(gs:∀c d,ContDiff ℝ 6 (fun S=>g S c d))
    (qp:0<q (A*A.transpose,a))(qc:q (A*A.transpose,a)<C)(ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1))(v:PairRow (p+1)):
    let R:Entries (p+1):=A*A.transpose
    let D:=fittedContrast j R H q a C k0 k g
    paramRows 4 0 D (0,v)=lin (k R) v.1.2.2.2 ∧
      paramRows 3 3 D (0,v)=CubeTensorMoments.bil (g R) v.1.2.2.1 v.2.2.2.1+CubeTensorMoments.bil (g R) v.2.2.2.1 v.1.2.2.1:=by
  intro R D
  let S:=pathScatter R v.1.2.1 v.2.2.1
  let F:=fittedReference (p+1) (pathPrecision H R v.1.2.1 v.2.2.1) (pathShift R v.1.2.1 v.2.2.1 v.1.1 v.2.1) S a
  have x:=zero_reference_germ j R H q a C k0 k g v qs ks gs qp qc ge
  have y:=zero_reference_germ j R H q a C (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) v qs (fun _=>contDiff_const) (fun _ _=>contDiff_const) qp qc ge
  have eq:(fun w:RowPlane=>D (((0,v),w.1),w.2))=ᶠ[𝓝 0] (fun w=>F (w,pairLevel R k g v w)-F (w,0)):=by
    filter_upwards [x,y] with w X Y
    change referenceOrdinate _ _ _ _ _ _ _ _ _ _-referenceOrdinate _ _ _ _ _ _ _ _ _ _=_
    rw [X,Y];simp [F,S,pairLevel,levelForm,rowMonomial,lin,CubeTensorMoments.bil]
  obtain ⟨_,ls,bs⟩:=path_bilinear_smooth R k g v ks gs
  have coeff:=physical_row_coefficients A H v.1.2.1 v.2.2.1 v.1.1 v.2.1 dg iv kp Kp ep al au sp _ _ _ _ _
    (ls v.1.2.2.2) (ls v.2.2.2.2) (bs v.1.2.2.1 v.1.2.2.1) ((bs v.1.2.2.1 v.2.2.2.1).add (bs v.2.2.2.1 v.1.2.2.1)) (bs v.2.2.2.1 v.2.2.2.1)
  have base:S 0=R:=by funext i l;simp [S,pathScatter]
  have z1:rowCoefficient 4 0 (fun w=>F (w,pairLevel R k g v w)-F (w,0))=lin (k (S 0)) v.1.2.2.2:=coeff.1
  have z2:rowCoefficient 3 3 (fun w=>F (w,pairLevel R k g v w)-F (w,0))=CubeTensorMoments.bil (g (S 0)) v.1.2.2.1 v.2.2.2.1+CubeTensorMoments.bil (g (S 0)) v.2.2.2.1 v.1.2.2.1:=coeff.2
  rw [base] at z1 z2
  exact ⟨(coefficient_congr 4 0 eq).trans z1,(coefficient_congr 3 3 eq).trans z2⟩
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.true_zero_coefficients
