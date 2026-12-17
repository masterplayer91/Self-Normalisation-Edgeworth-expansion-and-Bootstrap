import RankSampleMoments
open MeasureTheory Finset Set Real
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian OrdinaryCLT SampleMarks

def rawFaceRows {p n:ℕ}(x:Rows n p)(a h:ℝ):Whole p:=(((m2 x,a),h • m3 x),(mean x,h))

theorem whole_face_center {p n:ℕ}[NeZero n](x:Rows n p)(a h:ℝ):
    centerState (rawFaceRows x a h)=((inSample x,a),h • m3 (centered x)):=by
  have cv(i j):inSample x i j=m2 (centered x) i j:=by unfold inSample m2 ave;ring
  apply Prod.ext
  · apply Prod.ext
    · funext i j;change m2 x i j-mean x i*mean x j=inSample x i j;rw [cv,centered2]
    · rfl
  · funext i j k
    change h*m3 x i j k-h*(mean x i*m2 x j k+mean x j*m2 x i k+mean x k*m2 x i j)+2*h*mean x i*mean x j*mean x k=h*m3 (centered x) i j k
    rw [centered3];ring

theorem raw_standard_moments {p n:ℕ}[NeZero n](x:Rows n p):
    let d:=varianceScale x
    let P:=standardizedFitted x d
    CubeDensityChart.corrEntries (inSample x)=correl P ∧
    ∀i j k,parentThird P i j k=(d i*d j*d k)*m3 (centered x) i j k:=by
  intro d P
  constructor
  · funext i j;rw [fitted_correlation];unfold CubeDensityChart.corrEntries standardized d varianceScale;simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  · intro i j k
    unfold parentThird
    rw [standardizedFitted_int x d (fun z=>z i*z j*z k) (by fun_prop)]
    unfold m3 ave
    change (n:ℝ)⁻¹*∑t,d i*centered x t i*(d j*centered x t j)*(d k*centered x t k)=_
    simp only [div_eq_mul_inv];ring_nf
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro t _;ring

theorem norm_fit_third {p n:ℕ}[NeZero n](x:Rows n p)(a h:ℝ)(vp:∀i,0 < inSample x i i):
    let d:=varianceScale x;let P:=standardizedFitted x d
    let A:=centerState (rawFaceRows x a h);let T:FitState p:=((correl P,a),h • parentThird P)
    (CubeDensityChart.corrEntries A.1.1=CubeDensityChart.corrEntries T.1.1) ∧ A.1.2=T.1.2 ∧
        ∀i j k,fittedThird A i j k=fittedThird T i j k:=by
  intro d P A T
  obtain ⟨r,th⟩:=raw_standard_moments x
  have unit(i):correl P i i=1:=(standardizedFitted_std x vp i).2
  have nr:CubeDensityChart.corrEntries (correl P)=correl P:=by funext i j;simp [CubeDensityChart.corrEntries,standardized,unit]
  have Aeq:A=((inSample x,a),h • m3 (centered x)):=whole_face_center x a h
  rw [Aeq]
  refine ⟨r.trans nr.symm,rfl,?_⟩
  intro i j k
  change (h*m3 (centered x) i j k)/(sqrt (inSample x i i)*sqrt (inSample x j j)*sqrt (inSample x k k))=
    (h*parentThird P i j k)/(sqrt (correl P i i)*sqrt (correl P j j)*sqrt (correl P k k))
  simp only [unit,sqrt_one,mul_one,div_one];rw [th];simp [varianceScale,div_eq_mul_inv];ring

theorem same_fit_correction {p:ℕ}(Q T:FitState p)(cor:CubeDensityChart.corrEntries Q.1.1=CubeDensityChart.corrEntries T.1.1)
    (aa:Q.1.2=T.1.2)(mt:∀i j k,fittedThird Q i j k=fittedThird T i j k):
    upperScatterRadius Q.1=upperScatterRadius T.1 ∧ quantCubic Q=quantCubic T ∧ doubleCubic Q=doubleCubic T:=by
  have z:upperScatterRadius Q.1=upperScatterRadius T.1:=by simp only [upperScatterRadius,cor,aa]
  have mk(w):criticalMark w Q.1=criticalMark w T.1:=by simp only [criticalMark,cor,z]
  have f:fittedDensity Q.1=fittedDensity T.1:=by simp only [fittedDensity,mk]
  have r:rawCubic Q=rawCubic T:=by simp only [rawCubic,z,mt,mk]
  have b:biasCubic Q=biasCubic T:=by simp only [biasCubic,f,cor,mt,mk]
  exact ⟨z,by simp only [quantCubic,r,f],by simp only [doubleCubic,quantCubic,r,f,b]⟩

theorem corrected_data_face {p n:ℕ}[NeZero n](x:Rows n p)(a h:ℝ)(vp:∀i,0 < inSample x i i)(b:Bool)(j:Fin p):
    let P:=standardizedFitted x (varianceScale x)
    let t:FitState p:=((correl P,a),h • parentThird P)
    correctedFace b j (rawFaceRows x a h)=sqrt (m2 x j j)*(upperScatterRadius (correl P,a)+(if b then doubleCubic else quantCubic) t):=by
  intro P t
  obtain ⟨c,l,v⟩:=norm_fit_third x a h vp
  obtain ⟨r,q,d⟩:=same_fit_correction _ t c l v
  let A:=centerState (rawFaceRows x a h)
  change sqrt (m2 x j j)*(upperScatterRadius A.1+(if b then doubleCubic else quantCubic) A)=sqrt (m2 x j j)*(upperScatterRadius t.1+(if b then doubleCubic else quantCubic) t)
  have v':(if b then doubleCubic else quantCubic) A=(if b then doubleCubic else quantCubic) t:=by cases b <;> assumption
  exact congrArg (fun v:ℝ=>sqrt (m2 x j j)*v) (congrArg₂ (·+·) r v')
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.corrected_data_face
