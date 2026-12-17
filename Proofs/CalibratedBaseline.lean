import PhysicalBaselineFamily
import ZeroOmissionProbability
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube

theorem bare_base_region {p:ℕ}(R:Entries p)(a C:ℝ)(q:Entries p×ℝ→ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(u:ℝ):
    fittedRegion (fun s=>q (bareLevel R a k0 k g s)) C ((0,u),0)=closedBall 0 (min C (q (R,a+u*k0 R))):=by
  ext y;rw [mem_closedBall_zero_iff]
  have s:covMark (bareAxes R 0,y)=R:=by funext i j;simp [covMark,bareAxes]
  change _ ≤ min C (q (bareLevel R a k0 k g (((0,u),0),y))) ↔ _
  simp [bareLevel,s]

/-- A proof for the genuine central Gaussian rank ordinate. The cutoff q
may be any smooth extension of the operational Gaussian quantile agreeing
on a neighborhood of (R,a). Both the original and centered fitted events
use the same physical Gaussian numerator. -/
theorem calibrated_baseline {p:ℕ}(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)(dg:∀i,(A*A.transpose) i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qs:ContDiff ℝ 2 q)(ks:ContDiff ℝ 2 k0)(ls:∀i,ContDiff ℝ 2 (fun S=>k S i))(gs:∀i j,ContDiff ℝ 2 (fun S=>g S i j))
    (ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1))
    (cap:q (A*A.transpose,a)<C):
    let R:Entries (p+1):=A*A.transpose
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,
      |(∫y in fittedRegion (physicalFit q a k0 k g) C (bareAxes R z),gaussianKernel H 0 y)-
      baseFamily R H a C q k0 k g ((z,0),0)-z*k0 R|≤B*z^2:=by
  intro R
  have pos(i):0<R i i:=by rw [show R i i=1 from dg i];norm_num
  have cov:A*A.transpose=Matrix.of (corrEntries R):=by
    ext i j;simp [corrEntries,standardized,show R i i=1 from dg i,show R j j=1 from dg j,R]
  have rad(t:ℝ)(ha:η<t)(hb:t<1-η):scatterRadius (p+1) (R,t)=factorRadius A t:=
    (scatter_smooth_gaussian p 1 (by decide) A R pos cov kp Kp ep (ep.trans ha) hb.le sp).2
  have rb:q (R,a)=factorRadius A a:=ge.eq_of_nhds.trans (rad a al au)
  have qp:0<q (R,a):=rb ▸ positive_factor_radius p A dg ep (ep.trans al) au.le
  let F:=baseFamily R (H:Entries (p+1)) a C q k0 k g
  have ca:∀ᶠ u:ℝ in 𝓝 0,η<a+u*k0 R ∧ a+u*k0 R<1-η:=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually (Ioo_mem_nhds (by simpa using al) (by simpa using au))
  have tr:Tendsto (fun u:ℝ=>(R,a+u*k0 R)) (𝓝 0) (𝓝 (R,a)):=by
    have ct:Continuous (fun u:ℝ=>(R,a+u*k0 R)):=continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))
    simpa using (ct.continuousAt (x:=(0:ℝ))).tendsto
  have qc:=tr.eventually (qs.continuous.continuousAt.eventually (Iio_mem_nhds cap))
  have line:∀ᶠ u:ℝ in 𝓝 0,F ((0,u),0)=a+u*k0 R:=by
    filter_upwards [ca,tr.eventually ge,qc] with u hu r qu
    let h:=a+u*k0 R
    have qr:q (R,h)=factorRadius A h:=r.trans (rad h hu.1 hu.2)
    change (∫y in fittedRegion (fun s=>q (bareLevel R a k0 k g s)) C ((0,u),0),gaussianKernel H 0 y)=_
    rw [bare_base_region,min_eq_right qu.le,qr,cube_kernel_integral H 0 (positive_factor_radius p A dg ep (ep.trans hu.1) hu.2.le)]
    rw [←diagonal_cube_chart A H iv (positive_factor_radius p A dg ep (ep.trans hu.1) hu.2.le),←radius_is_diagonal]
    exact (gaussian_cube_level A dg ep (ep.trans hu.1) hu.2.le).2.2.2
  have f0:F ((0,0),0)=a:=by simpa using mem_of_mem_nhds line
  have cal:∀ᶠ u:ℝ in 𝓝 0,F ((0,u),0)=F ((0,0),0)+u*k0 R:=by simpa only [f0] using line
  obtain ⟨B,bp,est⟩:=diagonal_reference F (baseline_family_smooth R H a C q k0 k g qs ks ls gs qp cap) (k0 R) cal
  refine ⟨B,bp,?_⟩
  filter_upwards [est] with z ez
  simpa only [F,base_family_transport] using ez
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.calibrated_baseline
