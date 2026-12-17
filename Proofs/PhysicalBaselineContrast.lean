import FiniteFittedResponse
import UniformBaselineTaylor
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 500000

theorem zero_row_rank {p:ℕ}(z:ℝ)(R H:Entries p)(dg:∀i,R i i=1)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p):
    referenceOrdinate 0 R H q a C k0 k g (((z,0),0),0)=
      ∫y in fittedRegion (physicalFit q a k0 k g) C (bareAxes R z),gaussianKernel H 0 y:=by
  let w:PathDomain p:=(((z,0),0),0)
  have m:totalMark 0 R w=bareAxes R z:=by simp [w,totalMark,remainderScale,bareAxes]
  have pc:pathQ 0 R H w=H:=by ext i j;unfold pathQ;rw [m];simp [bareAxes,dg,w,remainderScale]
  have v:pathMean 0 R w=0:=by ext i;simp [pathMean,w]
  change (∫y in fittedRegion (physicalFit q a k0 k g) C (totalMark 0 R w),gaussianKernel (pathQ 0 R H w) (pathMean 0 R w) y)=_
  rw [m,pc,v]

theorem base_family_without_shift {p:ℕ}(z:ℝ)(R H:Entries p)(dg:∀i,R i i=1)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p):
    baseFamily R H a C q k0 k g ((z,0),0)=
      referenceOrdinate 0 R H q a C (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) (((z,0),0),0):=by
  rw [zero_row_rank z R H dg]
  unfold baseFamily
  suffices h:fittedRegion (fun s=>q (bareLevel R a k0 k g s)) C ((z,0),0)=fittedRegion (physicalFit q a (fun _=>0) (fun _ _=>0) (fun _ _ _=>0)) C (bareAxes R z) by rw [h]
  ext y
  change (‖y‖≤min C (q (bareLevel R a k0 k g (((z,0),0),y)))) ↔ _
  unfold fittedRegion physicalFit levelOffset bareLevel
  simp [lin,CubeTensorMoments.bil]

theorem pointwise_baseline_contrast {p:ℕ}(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)
    (dg:∀i,(A*A.transpose) i i=1){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)
    (ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qr:ContDiff ℝ 2 q)(r0:ContDiff ℝ 2 k0)(rk:∀c,ContDiff ℝ 2 (fun S=>k S c))
    (rg:∀c d,ContDiff ℝ 2 (fun S=>g S c d))(qc:q (A*A.transpose,a)<C)
    (ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1)):
    let R:Entries (p+1):=A*A.transpose
    let D:=fittedContrast 0 R H q a C k0 k g
    ∃L:ℝ,∀ᶠ z:ℝ in 𝓝 0,|D (((z,0),0),0)-z*k0 R|≤L*z^2:=by
  intro R D
  obtain ⟨L,_,bd⟩:=calibrated_baseline A H iv dg kp Kp ep al au sp C q k0 k g qr r0 rk rg ge qc
  refine ⟨L,?_⟩
  filter_upwards [bd] with z hz
  change abs (referenceOrdinate 0 R H q a C k0 k g (((z,0),0),0) - _ - _)≤_
  rw [zero_row_rank z R H dg]
  rw [base_family_without_shift z R H dg] at hz
  exact hz

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.pointwise_baseline_contrast
