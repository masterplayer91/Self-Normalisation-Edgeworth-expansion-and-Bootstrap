import FittedResponseParity
import CompactReferenceIdentity
import HomogeneousRowWindow
import SixthContractionBound

open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian

def reflectedAxes {p:ℕ}(s:Axes p):Axes p:=(s.1,s.2.1,-s.2.2.1,s.2.2.2)

theorem even_physical_marks {p:ℕ}(s:Axes p)(y:Vec p):
    covMark (reflectedAxes s,-y)=covMark (s,y) ∧
    cubicMark (reflectedAxes s,-y)= -cubicMark (s,y) ∧
    quarticMark (reflectedAxes s,-y)=quarticMark (s,y):=by
  refine ⟨?_,?_,?_⟩
  · funext i j;simp [covMark,uMark,reflectedAxes]
  · funext j;simp only [cubicMark,uMark,reflectedAxes,Pi.neg_apply];ring
  · funext j;simp only [quarticMark,uMark,reflectedAxes,Pi.neg_apply];ring

theorem even_physical_fit {p:ℕ}(q:Entries p×ℝ→ℝ)(a:ℝ)(k0:Entries p→ℝ)
    (k:Fourth p)(g:Paired p)(s:Axes p)(y:Vec p):
    physicalFit q a k0 k g (reflectedAxes s,-y)=physicalFit q a k0 k g (s,y):=by
  obtain ⟨cv,cb,qt⟩:=even_physical_marks s y
  simp only [physicalFit,levelOffset,cv,cb,qt,show (reflectedAxes s).1=s.1 from rfl,CubeTensorMoments.bil,Pi.neg_apply,mul_neg,neg_mul,neg_neg]

theorem reflected_reference {p:ℕ}(j z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)
    (a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:PairRow p)(u:RowPlane):
    referenceOrdinate j R H q a C k0 k g (((z,v),-u.1),-u.2)=
      referenceOrdinate j R H q a C k0 k g (((z,v),u.1),u.2):=by
  let w:PathDomain p:=(((z,v),u.1),u.2)
  let wn:PathDomain p:=(((z,v),-u.1),-u.2)
  let S:=totalMark j R w
  let F:=physicalFit q a k0 k g
  have ss:totalMark j R wn=reflectedAxes S:=by
    dsimp only [S,w,wn,totalMark,reflectedAxes,remainderScale,firstRow,secondRow]
    simp only [even_two.neg_pow,show ∀x:ℝ,(-x)^3= -(x^3) by intro x;ring,
      show ∀x:ℝ,(-x)^4=x^4 by intro x;ring,neg_smul,neg_add_rev,add_comm]
  have pr:pathQ j R H wn=pathQ j R H w:=by
    unfold pathQ;rw [ss];rfl
  have me:pathMean j R wn= -pathMean j R w:=by
    unfold pathMean;rw [ss];funext i
    dsimp only [wn,w,firstRow,secondRow,S,reflectedAxes,Pi.neg_apply];ring
  have ds:(fun y:Vec p=> -y)⁻¹' fittedRegion F C (reflectedAxes S)=fittedRegion F C S:=by
    ext y;change ‖-y‖≤min C (physicalFit q a k0 k g (reflectedAxes S,-y)) ↔ _
    rw [norm_neg,even_physical_fit];rfl
  have tr:=(Measure.measurePreserving_neg (volume:Measure (Vec p))).setIntegral_preimage_emb
    ((MeasurableEquiv.neg (Vec p)).measurableEmbedding)
    (gaussianKernel (pathQ j R H w) (-pathMean j R w)) (fittedRegion F C (reflectedAxes S))
  rw [ds] at tr
  have e(y:Vec p):gaussianKernel (pathQ j R H w) (-pathMean j R w) (-y)=
      gaussianKernel (pathQ j R H w) (pathMean j R w) y:=by
    unfold gaussianKernel
    rw [show -y- -pathMean j R w= -(y-pathMean j R w) by abel,neg_shape]
  simp_rw [e] at tr
  change (∫y in fittedRegion F C (totalMark j R wn),gaussianKernel (pathQ j R H wn) (pathMean j R wn) y)=_
  rw [ss,pr,me]
  exact tr.symm

/-- Odd total row degrees vanish at each finite omission level, for the true
Gaussian reference integral with the random, centered marks and boundary. -/
theorem odd_finite_reference {p:ℕ}(i l:ℕ)(odd:Odd (i+l))(j z:ℝ)(R H:Entries p)
    (q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:PairRow p):
    paramRows i l (referenceOrdinate j R H q a C k0 k g) (z,v)=0:=by
  apply reflected_coefficient _ _ _ _ odd
  intro w
  exact reflected_reference j z R H q a C k0 k g v w

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.odd_finite_reference
