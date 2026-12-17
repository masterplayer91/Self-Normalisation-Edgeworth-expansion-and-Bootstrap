import ScalarRemoveNoise
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ShiftedInversion GaussianSymbols CriticalProducts
set_option maxHeartbeats 1050000

theorem tangent_exp_integrable {p n:ℕ} (P:RowLaw p) (j:Fin p) {τ:ℝ} (ht:0≤τ) (r x a:ℝ):
    let f:=tangentRow j r τ x
    Integrable (fun y:Fin n→Vec p=>Real.exp (a*(∑i,f (y i)))) (Measure.pi (fun _=>(P:Measure _))):=by
  intro f
  let K:=exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2)
  have bd(v): a*f v≤K:=by
    have t:=cutPhase_bounded {j} ht (fun _=>r*a) (fun _=> -(r^2)*a*x/2) v
    rw [phase_tangent j r τ x a] at t
    exact (abs_le.mp t).2
  have m:Measurable (fun y:Fin n→Vec p=>Real.exp (a*∑i,f (y i))):=
    (measurable_const.mul (Finset.measurable_sum _ (fun i _=>(tangent_meas ..).comp (measurable_pi_apply i)))).exp
  apply (integrable_const (μ:=Measure.pi (fun _:Fin n=>(P:Measure _))) (Real.exp (n*K))).mono' m.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
  rw [Finset.mul_sum];simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _=>bd (y i)))

theorem finite_tangent_error {p n:ℕ} (P:RowLaw p) (j:Fin p) {q M τ r h x a b ρ₀ ρ σ T δ:ℝ}
    (hn:0<n) (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (x0:0≤x) (xh:x≤h) (ap:0<a) (ah:|a|≤h) (hτ:r*h*τ=1)
    (nr:(n:ℝ)*r^2=1) (hb:0<b) (hρ₀:0≤ρ₀) (ρ0:0≤ρ) (hρ:ρ<1) (gap:projectedGap P 1 b ρ₀)
    (budget:ρ₀+2*Real.exp (2*exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2))*
        firstMomentBound {j} M (fun _=>r*a) (fun _=> -(r^2)*a*x/2)+2*(M/τ^q)≤ρ)
    (sp:0<σ) (T0:0≤T) (dp:0<δ) (weak:Bool) :
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let C:=(24+136*Real.exp 2/24)*(1+M)
    let A:=1+C+2*(1+|γ|)^2+2*C^2
    let E:=2*Real.exp 1*A*n*((r*h)^q)+γ^2*r^2*h^6
    let N:=b^2/r^2
    let c:=min (1/4) ((n:ℝ)*((1-ρ^2)/8)/N)
    let H:=amplitude*(E+4)
    let R:=Real.exp (a^2/2)
    let I:=(R*amplitude*E+R*H*Real.exp (-(c/2)*T^2))*((sqrt (2*π))⁻¹^2*sqrt (π/(c/2)))+
       (sqrt (2*π)*σ)⁻¹*(R*H)*Real.exp (-c*N)
    let f:=tangentRow j r τ x
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let B:=fun (y:Fin n→Vec p)=>∑i,f (y i)
    16*A*n*((r*h)^q*(1+T/h)^8)≤1 → |γ| *r*(h*(1+T/h))^3≤1 →
    |μ.real (B ⁻¹' scalarUpper weak x)-survival normal x+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤
      I*Real.exp (σ^2*a^2/2-a*x+a*δ)/a+σ^2/δ^2+
      sqrt (3*(1+(γ*r)^2/6+(γ*r)^2*x^2/2))*(sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ)))+σ^2/δ^2):=by
  intro γ C A E N c H R I f μ B lc sk
  have est:=signed_frequency_integral P j hn hq q4 mom std τ1 r0 h1 x0 xh ap ah hτ nr hb hρ₀ ρ0 hρ gap budget sp T0 lc sk
  have bm:Measurable B:=Finset.measurable_sum _ fun i _=>(tangent_meas ..).comp (measurable_pi_apply i)
  have M0:0≤M:=(integral_nonneg (fun y:Vec p=>rpow_nonneg (abs_nonneg (y j)) q)).trans (mom j).2
  have amp:0≤amplitude:=by norm_num [amplitude]
  have I0:0≤I:=by dsimp [I,R,H,E,A,C];positivity
  letI :IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  exact remove_scalar μ B bm (γ*r) x a weak ap sp dp I0 (tangent_exp_integrable P j (by linarith) r x a) est
end SelfNormalized.ScalarTangent
