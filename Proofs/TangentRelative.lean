import ScalarReady
import ScalarBandwidth
open MeasureTheory Real Filter Set
noncomputable section
namespace SelfNormalized.ScalarTangent
open Experiments Specification
/-- Uniform tilted tail comparison for the actual hard-truncated affine tangent. -/
theorem tangent_relative {q M b ρ₀ ρ:ℝ} (q3:3≤q) (q4:q≤4) (M0:0≤M)
    (bp:0<b) (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    ∃η C:ℝ,0<η ∧ 0<C ∧ ∀ᶠ τ:ℝ in atTop,∀ {p n:ℕ} (P:RowLaw p)
    (j:Fin p) (r x h:ℝ) (weak:Bool),0<n → (n:ℝ)*r^2=1 → 0<r → 0≤x →
    max 1 x≤h → r*h*τ=1 → momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let u:=|γ| *r*h^3
    let F:=(n:ℝ)*τ^(-q)
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let B:=fun (y:Fin n→Vec p)=>∑i,tangentRow j r τ x (y i)
    F≤η → u≤η →
    |μ.real (B ⁻¹' scalarUpper weak x)-Deletion.gaussianTail x+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤
       C*Deletion.gaussianTail x*(F+u^2):=by
  let c:=min (1/4) (((1-ρ^2)/8)/b^2)
  have pos:0<1-ρ^2:=by nlinarith only [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]
  have cp:0<c:=lt_min (by norm_num) (by positivity)
  obtain ⟨η,K,H0,ep,kp,hp,ready⟩:=tangent_ready q3 q4 M0 bp rn rg r1
  obtain ⟨C,τ0,cp',_,wb⟩:=bandwidth_relative bp cp kp hp.le
  refine ⟨η,C,ep,cp',?_⟩
  filter_upwards [ready,eventually_ge_atTop τ0] with τ bounds cut
  intro p n P j r x h weak hn norm rp xn xh scale mom std gap γ u F μ B Fs us
  obtain ⟨T,E,H,T0,E0,eb,Hn,hb,suppress,floor,sk,physical⟩:=
    bounds P j r x h weak hn norm rp xn xh scale mom std gap Fs us
  let σ:=bandwidth (bandK c b) n
  let δ:=bandShift (bandK c b) n
  apply (physical σ δ (exp_pos _) (exp_pos _)).trans
  exact wb hn cut rp norm scale ((le_max_left ..).trans xh) xn ((le_max_right ..).trans xh)
    E0 eb Hn hb floor sk suppress
end SelfNormalized.ScalarTangent
#print axioms SelfNormalized.ScalarTangent.tangent_relative
