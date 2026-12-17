import IntegratedOmissionBudget
import OmissionMeasurability
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 600000
set_option maxRecDepth 1600

def fourthRemainder {p:ℕ}(D:PathDomain p→ℝ)(R:Entries p)(k:Fourth p)
    (z:ℝ)(x s:Vec p):ℝ:=
  let d:=fun b=>paramRows 4 0 D (z,(chosenRow R x s b,chosenRow R 0 0 false))-
    lin (k R) (upperMark 4 x b)
  d true-d false

def pairedRemainder {p:ℕ}(D:PathDomain p→ℝ)(R:Entries p)(g:Paired p)
    (z:ℝ)(x y s t:Vec p):ℝ:=
  let d:=fun b e=>paramRows 3 3 D (z,(chosenRow R x s b,chosenRow R y t e))-
    (CubeTensorMoments.bil (g R) (upperMark 3 x b) (upperMark 3 y e)+
     CubeTensorMoments.bil (g R) (upperMark 3 y e) (upperMark 3 x b))
  d true true-d false true-d true false+d false false

/-- Weighted price of the actual finite-omission replacement errors. For z=1/n
and t= n(n-1)/(2n^3) both Gaussian row-jet errors integrated together use
one sixth moment, with a constant independent of the generating row law. -/
theorem integrated_fitted_prices {p:ℕ}(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)
    (dg:∀i,(A*A.transpose) i i=1){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)
    (ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qr:ContDiff ℝ 7 q)(r0:ContDiff ℝ 7 k0)(rk:∀c,ContDiff ℝ 7 (fun S=>k S c))
    (rg:∀c d,ContDiff ℝ 7 (fun S=>g S c d))(qp:0<q (A*A.transpose,a))(qc:q (A*A.transpose,a)<C)
    (ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1)):
    let R:Entries (p+1):=A*A.transpose
    let D₁:=fittedContrast 1 R H q a C k0 k g
    let D₂:=fittedContrast 2 R H q a C k0 k g
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀(μ:Measure (Vec (p+1)×Vec (p+1))),
      IsProbabilityMeasure μ→
      let r:=fun u:Vec (p+1)×Vec (p+1)=>rowRadius R u.1 u.2
      Integrable (fun u=>r u^6) μ→
      |z*(∫u,fourthRemainder D₁ R k z u.1 u.2 ∂μ)+
       t*(∫v,pairedRemainder D₂ R g z v.1.1 v.2.1 v.1.2 v.2.2 ∂μ.prod μ)|≤
         B*z^2*(∫u,r u^6 ∂μ):=by
  intro R D₁ D₂
  obtain ⟨B,bp,coeff⟩:=finite_contrast_coefficients A H iv dg kp Kp ep al au sp C q k0 k g qr r0 rk rg qp qc ge
  refine ⟨3*(4*B),by positivity,?_⟩
  filter_upwards [coeff] with z hz
  intro t ht μ prob r im
  letI:IsProbabilityMeasure μ:=prob
  have zp:0≤z:=ht.1.trans ht.2
  have absz:|z|=z:=abs_of_nonneg zp
  have r1(u):1≤r u:=(bounded_dilated_choice R u.1 u.2 true).1
  apply integrated_omission_bound μ r r1 im _ _ (show 0≤4*B by positivity) zp ht.1 ht.2
  · intro u
    have f:=(hz u.1 0 u.2 0 true false).1
    have h:=(hz u.1 0 u.2 0 false false).1
    rw [absz] at f h
    unfold fourthRemainder
    apply (abs_sub ..).trans
    have nn:0≤B*z*r u^4:=by positivity
    apply (add_le_add f h).trans
    change B*z*r u^4+B*z*r u^4≤4*B*z*r u^4
    linarith only [nn]
  · intro v
    have F(b e:Bool):=(hz v.1.1 v.2.1 v.1.2 v.2.2 b e).2
    simp_rw [absz] at F
    let d:=fun b e=>paramRows 3 3 D₂ (z,(chosenRow R v.1.1 v.1.2 b,chosenRow R v.2.1 v.2.2 e))-
      (CubeTensorMoments.bil (g R) (upperMark 3 v.1.1 b) (upperMark 3 v.2.1 e)+
       CubeTensorMoments.bil (g R) (upperMark 3 v.2.1 e) (upperMark 3 v.1.1 b))
    change |d true true-d false true-d true false+d false false|≤_
    change ∀b e,|d b e|≤B*z*r v.1^3*r v.2^3 at F
    have f:=abs_le.mp (F true true);have g:=abs_le.mp (F false true)
    have h:=abs_le.mp (F true false);have j:=abs_le.mp (F false false)
    apply abs_le.mpr;constructor <;> linarith only [f.1,f.2,g.1,g.2,h.1,h.2,j.1,j.2]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.integrated_fitted_prices
