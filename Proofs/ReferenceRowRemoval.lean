import PhysicalBaselineCoefficients
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian ProjectedSandwich
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000

def bareOmission {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(v:PairRow p)(w:RowPlane):ℝ:=
  referenceOrdinate j e.1 e.2.1 q e.2.2 C 0 0 0 (((0,v),w.1),w.2)

/-- The Gaussian radius of a standardized scatter matrix is scale invariant,
including for raw positive multiples away from the correlation chart. -/
theorem radius_smul {p}(R:Entries p)(dg:∀i,R i i=1)(a t:ℝ)(pos:0<t):
    scatterRadius p (t • R,a)=scatterRadius p (R,a):=by
  have eq:corrEntries (t • R)=corrEntries R:=by
    funext i j
    change t*R i j/(sqrt (t*R i i)*sqrt (t*R j j))=R i j/(sqrt (R i i)*sqrt (R j j))
    simp only [dg,mul_one,sqrt_one,one_mul, div_one, mul_self_sqrt pos.le]
    field_simp
  simp [scatterRadius,eq]

theorem single_reference_radial {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(dg:∀i,e.1 i i=1)
    (ge:q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius p)(qp:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C)
    (x:Vec p)(v:RawRow p):
    rowCoefficient 4 0 (bareOmission j C q e (chosenRow e.1 0 x false,v))=
    rowCoefficient 4 0 (bareOmission j C (fun _=>q (e.1,e.2.2)) e (chosenRow e.1 0 x false,v)):=by
  let B:PairRow p:=(chosenRow e.1 0 x false,v)
  let W:ℝ→PathDomain p:=fun t=>(((0,B),t),0)
  let T:=fun t:ℝ=>totalMark j e.1 (W t)
  let S:=fun t:ℝ=>(1+t^2) • e.1
  have sc(t): (T t).2.1=S t:=by
    funext i l
    simp [W,B,T,S,totalMark,remainderScale,firstRow,secondRow,chosenRow,lowerScatter];ring
  have ss:Continuous S:=(continuous_const.add (continuous_id.pow 2)).smul continuous_const
  have lim:Tendsto (fun t:ℝ=>(S t,e.2.2)) (𝓝 0) (𝓝 (e.1,e.2.2)):=by simpa [S] using (ss.prodMk continuous_const).continuousAt (x:=0) |>.tendsto
  have evt:(fun t:ℝ=>bareOmission j C q e B (t,0))=ᶠ[𝓝 0]
    (fun t=>bareOmission j C (fun _=>q (e.1,e.2.2)) e B (t,0)):=by
    filter_upwards [lim.eventually ge] with t ht
    have val:q (S t,e.2.2)=q (e.1,e.2.2):=ht.trans ((radius_smul e.1 dg e.2.2 (1+t^2) (by positivity)).trans ge.eq_of_nhds.symm)
    have e1:min C (rawRadius q e.2.2 0 0 (T t).2.1 (T t).2.2.1 (T t).2.2.2)=q (e.1,e.2.2):=by simpa [rawRadius,CubeTensorMoments.lin,CubeTensorMoments.bil,sc,val] using min_eq_right cap.le
    have e2:min C (rawRadius (fun _=>q (e.1,e.2.2)) e.2.2 0 0 (T t).2.1 (T t).2.2.1 (T t).2.2.2)=q (e.1,e.2.2):=min_eq_right cap.le
    have v1:=zero_ordinate_eq j e.1 e.2.1 q e.2.2 C 0 0 0 B (t,0) (e1 ▸ qp)
    have v2:=zero_ordinate_eq j e.1 e.2.1 (fun _=>q (e.1,e.2.2)) e.2.2 C 0 0 0 B (t,0) (show 0<min C (rawRadius (fun _=>q (e.1,e.2.2)) e.2.2 0 0 (T t).2.1 (T t).2.2.1 (T t).2.2.2) by rw [e2];exact qp)
    dsimp only at v1 v2
    rw [e1] at v1;rw [e2] at v2
    exact v1.trans v2.symm
  change rowCoefficient 4 0 (bareOmission j C q e B)=rowCoefficient 4 0 (bareOmission j C (fun _=>q (e.1,e.2.2)) e B)
  unfold rowCoefficient partialY;simp only [iteratedDeriv_zero];rw [evt.iteratedDeriv_eq 4]

theorem bare_omission_smooth {p}(j C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(e:Nuisance (p+1))(v:PairRow (p+1))
    (dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qm:Measurable q)(qs:ContDiffAt ℝ 6 q (e.1,e.2.2))
    (pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    ContDiffAt ℝ 6 (bareOmission j C q e v) 0:=by
  have sm:=reference_ordinate_regular p 6 (by decide) j e.1 e.2.1 dg det e.2.2 C q 0 0 0 qm
    measurable_const (fun _=>measurable_const) (fun _ _=>measurable_const) qs contDiffAt_const
    (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const) pos cap v
  let f:=fun w:RowPlane=>((((0:ℝ),v),w.1),w.2)
  have ff:ContDiff ℝ 6 f:=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  exact sm.comp (0:RowPlane) ff.contDiffAt

theorem bare_dilate {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(v:PairRow p)
    (sm:ContDiffAt ℝ 6 (bareOmission j C q e v) 0)(c d:ℝ):
    rowCoefficient 3 3 (bareOmission j C q e (dilatePair c d v))=c^3*d^3*rowCoefficient 3 3 (bareOmission j C q e v):=by
  have eq:(bareOmission j C q e (dilatePair c d v))=fun w=>bareOmission j C q e v (c*w.1,d*w.2):=funext (ordinate_dilate j 0 c d e.1 e.2.1 q e.2.2 C 0 0 0 v)
  rw [eq];exact coefficient_rescale 3 3 _ sm c d

theorem factor_symmetric {p}(A:Mat p):MeasurePreserving (fun x:Vec p=>-x) (factorLaw A) (factorLaw A):=by
  let L:Vec p→L[ℝ]Vec p:=(Matrix.toLin' A).toContinuousLinearMap
  exact Symmetry.gaussianImage_symmetric (fun _=>1) L

/-- The fourth term with a reference numerator is covered by scale invariance.
For each term with a reference numerator in a degree-three slot, reflection
kills the integral, without any moment assumption on the other row. -/
theorem integrated_reference_cubics {p}(j C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(e:Nuisance (p+1))(A:Mat (p+1))
    (v:RawRow (p+1))(dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qm:Measurable q)
    (qs:ContDiffAt ℝ 6 q (e.1,e.2.2))(pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    (∫y,rowCoefficient 3 3 (bareOmission j C q e (chosenRow e.1 0 y false,v)) ∂factorLaw A)=0 ∧
    (∫y,rowCoefficient 3 3 (bareOmission j C q e (v,chosenRow e.1 0 y false)) ∂factorLaw A)=0:=by
  have negRef(x):dilateRow (-1) (chosenRow e.1 0 x false)=chosenRow e.1 0 (-x) false:=by
    norm_num [dilateRow,chosenRow,upperMark]
  have idd:dilateRow 1 v=v:=by simp [dilateRow]
  let f:=fun y=>rowCoefficient 3 3 (bareOmission j C q e (chosenRow e.1 0 y false,v))
  let g:=fun y=>rowCoefficient 3 3 (bareOmission j C q e (v,chosenRow e.1 0 y false))
  have fx(x):f (-x)= -f x:=by
    have sm:=bare_omission_smooth j C q e (chosenRow e.1 0 x false,v) dg det qm qs pos cap
    simpa [f,dilatePair,negRef,idd,show ((-1:ℝ)^3)= -1 by norm_num] using bare_dilate j C q e _ sm (-1) 1
  have gx(x):g (-x)= -g x:=by
    have sm:=bare_omission_smooth j C q e (v,chosenRow e.1 0 x false) dg det qm qs pos cap
    simpa [g,dilatePair,negRef,idd,show ((-1:ℝ)^3)= -1 by norm_num] using bare_dilate j C q e _ sm 1 (-1)
  have i:∀k:Vec (p+1)→ℝ,(∀x,k (-x)= -k x)→(∫x,k x ∂factorLaw A)=0:=by
    intro k h
    have u:=(factor_symmetric A).integral_comp measurableEmbedding_neg k
    change (∫x,k (-x) ∂factorLaw A)=_ at u
    simp_rw [h,integral_neg] at u
    linarith
  exact ⟨i f fx,i g gx⟩
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.single_reference_radial
#print axioms SelfNormalized.CubeDensityChart.integrated_reference_cubics
