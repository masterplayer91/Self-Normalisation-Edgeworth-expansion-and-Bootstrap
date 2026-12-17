import ScalarTailBand
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Complex
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder EndpointVariance ShiftedInversion
set_option maxHeartbeats 1100000

theorem signed_frequency_integral {p n:ℕ} (P:RowLaw p) (j:Fin p) {q M τ r h x a b ρ₀ ρ σ T:ℝ}
    (hn:0<n) (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (x0:0≤x) (xh:x≤h) (ap:0<a) (ah:|a|≤h) (hτ:r*h*τ=1)
    (nr:(n:ℝ)*r^2=1) (hb:0<b) (hρ₀:0≤ρ₀) (ρ0:0≤ρ) (hρ:ρ<1) (gap:projectedGap P 1 b ρ₀)
    (budget:ρ₀+2*Real.exp (2*exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2))*
        firstMomentBound {j} M (fun _=>r*a) (fun _=> -(r^2)*a*x/2)+2*(M/τ^q)≤ρ)
    (sp:0<σ) (T0:0≤T) :
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let C:=(24+136*Real.exp 2/24)*(1+M)
    let A:=1+C+2*(1+|γ|)^2+2*C^2
    let E:=2*Real.exp 1*A*n*((r*h)^q)+γ^2*r^2*h^6
    let N:=b^2/r^2
    let c:=min (1/4) ((n:ℝ)*((1-ρ^2)/8)/N)
    let H:=amplitude*(E+4)
    let R:=Real.exp (a^2/2)
    let f:=tangentRow j r τ x
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let B:=fun (y:Fin n→Vec p) (_:Fin 1)=>∑i,f (y i)
    let Q:=tangentScore (γ*r) x
    16*A*n*((r*h)^q*(1+T/h)^8)≤1 → |γ| *r*(h*(1+T/h))^3≤1 →
    (sqrt (2*π)*σ)⁻¹*(∫v:V 1,‖transform μ (fun _=>1) B (fun _=>a) (σ⁻¹ • v)-
         transform GaussianSymbols.normal Q (fun y _=>y) (fun _=>a) (σ⁻¹ • v)‖ ∂freq 1) ≤
    (R*amplitude*E+R*H*Real.exp (-(c/2)*T^2))*((sqrt (2*π))⁻¹^2*sqrt (π/(c/2)))+
       (sqrt (2*π)*σ)⁻¹*(R*H)*Real.exp (-c*N) :=by
  intro γ C A E N c H R f μ B Q lim sk
  let d:=fun v:ℝ=>tangentM P j r τ x n (line a v)-signedM (γ*r) x (line a v)
  have h0:0<h:=by linarith
  have M0:0≤M:=(integral_nonneg (fun y:Vec p=>rpow_nonneg (abs_nonneg (y j)) q)).trans (mom j).2
  have A0:0≤A:=by dsimp [A,C];positivity
  have E0:0≤E:=by dsimp [E];positivity
  have amp:0≤amplitude:=by norm_num [amplitude]
  have Np:0<N:=by dsimp [N];positivity
  have gpos:0<1-ρ^2:=by nlinarith only [mul_pos (sub_pos.mpr hρ) (by linarith:0<1+ρ)]
  have cp:0<c:=lt_min (by norm_num) (by dsimp [N];positivity)
  have low (v:ℝ)(vt:v^2≤T^2):‖d v‖≤R*amplitude*E*Real.exp (-v^2/4):=by
    have absT:|v|≤T:=(sq_le_sq₀ (abs_nonneg v) T0).mp (by rwa [sq_abs])
    have y:1+|v|/h≤1+T/h:=by gcongr
    have y0:0≤1+|v|/h:=by positivity
    have lc:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y 8) (rpow_nonneg (mul_nonneg r0.le h0.le) q))
      (by positivity:0≤16*A*n)
    have sc:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h0.le y0) (mul_le_mul_of_nonneg_left y h0.le) 3) (mul_nonneg (abs_nonneg γ) r0.le)
    exact damped_low P j hn hq q4 mom std τ1 r0 h1 x0 xh ah hτ nr (lc.trans lim) (sc.trans sk)
  have at0:=low 0 (by simpa using sq_nonneg T)
  simp only [zero_pow (by decide:2≠0),neg_zero,zero_div,Real.exp_zero,mul_one] at at0
  have s0:|γ*r| * h^3≤1:=by
    rw [abs_mul,abs_of_pos r0]
    have y:1≤1+T/h:=by linarith only [div_nonneg T0 h0.le]
    have hh:h≤h*(1+T/h):=by simpa using mul_le_mul_of_nonneg_left y h0.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hh 3) (mul_nonneg (abs_nonneg γ) r0.le)).trans sk
  have tail(v:ℝ):‖d v‖≤R*H*Real.exp (-c*min (v^2) N):=by
    have t:=damped_tail P j hn mom (by linarith only [hq]) (by linarith) hb hρ₀ ρ0 hρ gap r0 h1 x0 xh ah s0 budget
      (mul_nonneg amp E0) (by simpa [R,mul_assoc] using at0) v
    convert t using 2 <;> dsimp only [H] <;> ring
  have eq(v:V 1):transform μ (fun _=>1) B (fun _=>a) (σ⁻¹ • v)-
         transform GaussianSymbols.normal Q (fun y _=>y) (fun _=>a) (σ⁻¹ • v)=d (v 0/σ):=by
    have e:=signed_difference (P:Measure (Vec p)) f n (γ*r) x a ap (σ⁻¹ • v)
    have sv:(σ⁻¹ • v) 0=v 0/σ:=by simp [div_eq_mul_inv,mul_comm]
    simpa only [d,tangentM,signedM,sv] using e
  simp_rw [eq]
  apply band_integral sp cp (by dsimp [R];positivity) (by dsimp [R,H];positivity) d ((tangentM_meas ..).sub (signedM_meas ..)) _ (fun v _=>tail v)
  intro t tt
  apply (low t tt).trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [R];positivity)
  apply Real.exp_le_exp.mpr
  have cc:=mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) ((n:ℝ)*((1-ρ^2)/8)/N)) (sq_nonneg t)
  change -t^2/4≤ -c*t^2;dsimp only [c];linarith only [cc]
end SelfNormalized.ScalarTangent
