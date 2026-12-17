import ScalarDamping
noncomputable section
open Complex MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 800000

def tangentRow {p} (j:Fin p) (r τ x:ℝ) (y:Vec p) :ℝ :=
   r*(truncate τ (y j)-x*r/2*((truncate τ (y j))^2-1))

theorem phase_tangent {p} (j:Fin p) (r τ x a:ℝ):
    cutPhase {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2)=fun y=>a*tangentRow j r τ x y:=by
  funext y;simp [cutPhase,tangentRow];ring

theorem tangent_meas {p} (j:Fin p) (r τ x:ℝ):Measurable (tangentRow j r τ x):=by
  have h:=cutPhase_measurable {j} τ (fun _=>r*1) (fun _=> -(r^2)*1*x/2)
  simpa only [phase_tangent,one_mul] using h

theorem tangent_plateau {p n:ℕ} (P:RowLaw p) (j:Fin p)
    {q M τ b ρ₀ ρ r:ℝ} (hn:0<n) (mom:momentBound P q M) (hq:2≤q) (ht:0<τ)
    (hb:0<b) (hρ₀:0≤ρ₀) (ρ0:0≤ρ) (hρ:ρ<1) (gap:projectedGap P 1 b ρ₀) (r0:0<r)
    (a x v:ℝ)
    (budget:ρ₀+2*Real.exp (2*exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2))*
        firstMomentBound {j} M (fun _=>r*a) (fun _=> -(r^2)*a*x/2)+2*(M/τ^q)≤ρ) :
    let μ:=(P:Measure (Vec p))
    let f:=tangentRow j r τ x
    let Z:=∫y,Real.exp (a*f y) ∂μ
    let z:ℂ:=(a:ℂ)+(v:ℂ)*Complex.I
    let N:=b^2/r^2
    let c:=(n:ℝ)*((1-ρ^2)/8)/N
    ‖(∫y,Complex.exp (z*(f y:ℂ)) ∂μ)^n‖≤Z^n*Real.exp (-c*min (v^2) N) :=by
  intro μ f Z z N c
  let ν:=μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ (fun y=>a*f y) y))
  let K:=exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2)
  have K0:0≤K:=by dsimp [K,exponentBound];simp only [Finset.sum_singleton];positivity
  have fm:=tangent_meas j r τ x
  have ft (y):|a*f y|≤K:=by
    have hh:=cutPhase_bounded {j} ht.le (fun _=>r*a) (fun _=> -(r^2)*a*x/2) y
    rw [phase_tangent j r τ x a] at hh
    exact hh
  have norm:=normalized_tilt μ (fun y=>a*f y) (measurable_const.mul fm) K K0 ft
  letI : IsProbabilityMeasure ν:=norm.2.2.2.1
  let μn:=Measure.pi (fun _:Fin n=>ν)
  let S:=fun u:Fin n→Vec p=>∑i,f (u i)
  have e:cutPhase {j} τ (fun _=>r) (fun _=> -(r^2)*x/2)=f:=by
    simpa only [mul_one,one_mul] using phase_tangent j r τ x 1
  have d:=TiltedHalf.characteristic (m:=n) P j hn mom hq ht hb hρ₀ ρ0 hρ gap r0 a x budget v
  have dd:‖charFun (μn.map S) v‖≤Real.exp (-c*min (v^2) N):=by
    simpa only [phase_tangent,e] using d
  have restored:=single_row_restore μ f fm a v K K0 ft
  change (∫y,Complex.exp (z*(f y:ℂ)) ∂μ)=(Z:ℂ)*(∫y,Complex.exp (((v*f y:ℝ):ℂ)*Complex.I) ∂ν) at restored
  rw [restored,mul_pow,norm_mul,←show charFun (μn.map S) v=_ from iid_characteristic_power ν n f fm v,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤Z by unfold Z;positivity)]
  exact mul_le_mul_of_nonneg_left dd (by unfold Z;positivity)
end SelfNormalized.ScalarTangent
