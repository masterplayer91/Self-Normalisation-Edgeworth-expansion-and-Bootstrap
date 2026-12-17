import UniformPlainPrices
import UniformIntegratedResponse
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

/-- Both signed jets of the unmodified fitted critical radius can be moved
to the zero-omission anchor at total cost O(z² E W⁶). The single row
consumes degree four. The two distinct rows consume degree three each. -/
theorem integrated_plain_omission {p}(C:ℝ)(q:FisherState (p+1)→ℝ)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (dg:∀e∈K,∀i,e.1 i i=1)(hd:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))
    (cap:∀e∈K,q (e.1,e.2.2)<C)(qr:ContDiff ℝ 7 q):
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀t∈Icc 0 z,∀e∈K,∀(Ω:Type)[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
      (X Y:Ω→Vec (p+1)),
      let R:=e.1
      let D:=fun j=>plainReference j C q e
      let W:=fun x=>rowRadius R (X x) (Y x)
      let f:=fun u x=>fourthRemainder (D 1) R 0 u (X x) (Y x)
      let g:=fun u (v:Ω×Ω)=>pairedRemainder (D 2) R 0 u (X v.1) (X v.2) (Y v.1) (Y v.2)
      Integrable (fun x=>W x^6) μ→Integrable (f z) μ→Integrable (f 0) μ→Integrable (g z) (μ.prod μ)→Integrable (g 0) (μ.prod μ)→
      |z*((∫x,f z x ∂μ)-(∫x,f 0 x ∂μ))+t*((∫v,g z v ∂μ.prod μ)-(∫v,g 0 v ∂μ.prod μ))|≤B*z^2*(∫x,W x^6 ∂μ):=by
  obtain ⟨U,up,Uv⟩:=uniform_plain_price 4 0 1 C q K hk dg hd qp cap (qr.of_le (by decide))
  obtain ⟨V,vp,Vv⟩:=uniform_plain_price 3 3 2 C q K hk dg hd qp cap qr
  let H:=4*(U+V)
  have hp:0≤H:=by dsimp [H];positivity
  refine ⟨3*H,by positivity,?_⟩
  filter_upwards [Uv,Vv] with z hz hy
  intro t tbd e he Ω _ μ _ X Y R D W f g im fz f0 gz g0
  have zp:0≤z:=tbd.1.trans tbd.2
  have w1(x):1≤W x:=(bounded_dilated_choice R (X x) (Y x) true).1
  have h4(a):|f z a-f 0 a|≤H*z*W a^4:=by
    let d:=fun b=>paramRows 4 0 (D 1) (z,(chosenRow R (X a) (Y a) b,chosenRow R 0 0 false))-
       paramRows 4 0 (D 1) (0,(chosenRow R (X a) (Y a) b,chosenRow R 0 0 false))
    have h(b):|d b|≤U*z*W a^4:=by
      have p:=(hz e he (X a) 0 (Y a) 0 b false).2
      simpa only [abs_of_nonneg zp,pow_zero,mul_one] using p
    have eq:f z a-f 0 a=d true-d false:=by dsimp [f,fourthRemainder,d];ring
    rw [eq]
    have a0:0≤z*W a^4:=by positivity
    apply (abs_sub ..).trans ((add_le_add (h true) (h false)).trans _)
    dsimp only [H];nlinarith only [mul_nonneg up a0,mul_nonneg vp a0]
  have h33(v:Ω×Ω):|g z v-g 0 v|≤H*z*W v.1^3*W v.2^3:=by
    let d:=fun b k=>paramRows 3 3 (D 2) (z,(chosenRow R (X v.1) (Y v.1) b,chosenRow R (X v.2) (Y v.2) k))-
       paramRows 3 3 (D 2) (0,(chosenRow R (X v.1) (Y v.1) b,chosenRow R (X v.2) (Y v.2) k))
    have h(b k):|d b k|≤V*z*W v.1^3*W v.2^3:=by
      have p:=(hy e he (X v.1) (X v.2) (Y v.1) (Y v.2) b k).2
      simpa only [abs_of_nonneg zp,mul_assoc] using p
    have eq:g z v-g 0 v=d true true-d false true-d true false+d false false:=by
      dsimp [g,pairedRemainder,d];ring
    rw [eq]
    have a0:0≤z*W v.1^3*W v.2^3:=mul_nonneg (mul_nonneg zp (pow_nonneg (zero_le_one.trans (w1 _)) _)) (pow_nonneg (zero_le_one.trans (w1 _)) _)
    obtain ⟨a,b⟩:=abs_le.mp (h true true);obtain ⟨c,d⟩:=abs_le.mp (h false true)
    obtain ⟨i,j⟩:=abs_le.mp (h true false);obtain ⟨k,l⟩:=abs_le.mp (h false false)
    apply abs_le.mpr;constructor <;> dsimp only [H] <;> nlinarith only [a,b,c,d,i,j,k,l,mul_nonneg up a0]
  rw [←integral_sub fz f0,←integral_sub gz g0]
  exact integrated_omission_bound μ W w1 im _ _ hp zp tbd.1 tbd.2 h4 h33
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.integrated_plain_omission
