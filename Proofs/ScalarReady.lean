import ScalarCentralCut
import ScalarUnsmoothed
import AdaptiveMarkedLog
import AdaptiveGauges
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ShiftedInversion GaussianSymbols CriticalProducts
set_option maxHeartbeats 1300000

def physicalBound (n r b c x E H T β σ δ:ℝ):ℝ:=
  let a:=max 1 x
  let N:=b^2/r^2
  let R:=Real.exp (a^2/2)
  let I:=(R*amplitude*E+R*H*Real.exp (-(c/2)*T^2))*((sqrt (2*π))⁻¹^2*sqrt (π/(c/2)))+
     (sqrt (2*π)*σ)⁻¹*(R*H)*Real.exp (-c*N)
  I*Real.exp (σ^2*a^2/2-a*x+a*δ)/a+σ^2/δ^2+
    sqrt (3*(1+β^2/6+β^2*x^2/2))*(sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ)))+σ^2/δ^2)

theorem tangent_ready {q M b ρ₀ ρ:ℝ} (q3:3≤q) (q4:q≤4) (M0:0≤M) (bp:0<b) (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    let c:=min (1/4) (((1-ρ^2)/8)/b^2)
    ∃η K H0:ℝ,0<η ∧ 0<K ∧ 0<H0 ∧ ∀ᶠ τ:ℝ in atTop,∀ {p n:ℕ} (P:RowLaw p) (j:Fin p) (r x h:ℝ) (weak:Bool),
    0<n → (n:ℝ)*r^2=1 → 0<r → 0≤x → max 1 x≤h → r*h*τ=1 →
    momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let u:=|γ| *r*h^3
    let F:=(n:ℝ)*τ^(-q)
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let B:=fun (y:Fin n→Vec p)=>∑i,tangentRow j r τ x (y i)
    F≤η → u≤η → ∃T E H:ℝ,0≤T ∧ 0≤E ∧ E≤K*(F+u^2) ∧ 0≤H ∧ H≤H0 ∧
      exp (-(c/2)*T^2)≤K*F ∧ 1/n≤F ∧ |γ*r| *h^3≤1 ∧ ∀σ δ:ℝ,0<σ → 0<δ →
      |μ.real (B ⁻¹' scalarUpper weak x)-Deletion.gaussianTail x+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤
        physicalBound n r b c x E H T (γ*r) σ δ:=by
  intro c
  let J:=1+M
  let C:=(24+136*Real.exp 2/24)*(1+M)
  let A:=1+C+2*(1+J)^2+2*C^2
  have J1:1≤J:=by dsimp [J];linarith
  have Cp:0<C:=by dsimp [C];positivity
  have A1:1≤A:=by dsimp [A];linarith only [Cp,sq_nonneg (1+J),sq_nonneg C]
  have gp:0<1-ρ^2:=by nlinarith only [mul_pos (sub_pos.mpr r1) (by linarith:0<1+ρ)]
  have cp:0<c:=lt_min (by norm_num) (by positivity)
  obtain ⟨η,U,ep,Up,Hcut⟩:=central_cut q3 q4 A1 J1 cp
  let K:=max U (1+2*exp 1*A)
  have Kp:0<K:=Up.trans_le (le_max_left ..)
  let H0:=amplitude*(2*K+4)
  have amp:0<amplitude:=by norm_num [amplitude]
  obtain ⟨D,hd⟩:=eventually_atTop.mp (TiltedHalf.face_budget (show 2≤q by linarith) M0 (by norm_num :(0:ℝ)<1) rg)
  refine ⟨min η 1,K,H0,lt_min ep zero_lt_one,Kp,by dsimp [H0];positivity,?_⟩
  filter_upwards [Hcut,eventually_ge_atTop (exp (1*D)),eventually_ge_atTop (1:ℝ)] with τ base large τ1
  intro p n P j r x h weak hn nr rp x0 hbig rt mom std gap γ u F μ B small sk
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have h1:1≤h:=(le_max_left ..).trans hbig
  have xh:x≤h:=(le_max_right ..).trans hbig
  have hp:0<h:=by linarith
  have τp:0<τ:=by linarith
  have F0:0≤F:=by dsimp [F];positivity
  have F1:F≤1:=small.trans (min_le_right ..)
  have u0:0≤u:=by dsimp [u];positivity
  have u1:u≤1:=sk.trans (min_le_right ..)
  have gbound: |γ|≤J:=AdaptiveMarks.signed_skew_bound P j q3 mom
  obtain ⟨T,T0,l,s,m⟩:=base n1 rp h1 nr rt gbound (small.trans (min_le_left ..)) (sk.trans (min_le_left ..))
  let A':=1+C+2*(1+|γ|)^2+2*C^2
  have sA: A'≤A:=by
    dsimp only [A',A];gcongr
  have a0:0≤A':=by dsimp [A'];positivity
  let E:=2*exp 1*A'*n*(r*h)^q+γ^2*r^2*h^6
  let H:=amplitude*(E+4)
  have frac:(r*h)^q=τ^(-q):=by rw [rpow_neg τp.le,←inv_rpow τp.le,←eq_inv_of_mul_eq_one_left rt]
  have u2: u^2=γ^2*r^2*h^6:=by dsimp [u];rw [mul_pow,mul_pow,sq_abs];ring
  have ebd:E≤K*(F+u^2):=by
    have ka:= (mul_le_mul_of_nonneg_left sA (by positivity:0≤2*exp 1)).trans (show 2*exp 1*A≤K by dsimp [K];linarith only [le_max_right U (1+2*exp 1*A)])
    have k1:1≤K:=by dsimp [K];linarith only [le_max_right U (1+2*exp 1*A),mul_nonneg (show 0≤2*exp 1 by positivity) (by linarith only [A1]:0≤A)]
    dsimp only [E];rw [frac,←u2]
    have v:=mul_le_mul_of_nonneg_right ka F0
    have w:=mul_le_mul_of_nonneg_right k1 (sq_nonneg u)
    dsimp only [F] at v ⊢
    nlinarith only [v,w]
  have ep0:0≤E:=by dsimp [E];positivity
  have e2:E≤2*K:=by
    apply ebd.trans
    have uu:=pow_le_one₀ u0 u1 (n:=2)
    have a:=mul_le_mul_of_nonneg_left (add_le_add F1 uu) Kp.le
    linarith only [a]
  have kl:=mul_le_mul_of_nonneg_right (le_max_left U (1+2*exp 1*A)) F0
  have floor:1/n≤F:=(AdaptiveMarks.cutoff_floor q4 n1 τ1 h1 rp rt nr).1
  have actual:|γ*r| *h^3≤1:=by rw [abs_mul,abs_of_pos rp];exact u1
  have hH:H≤H0:=mul_le_mul_of_nonneg_left (add_le_add_right e2 4) amp.le
  refine ⟨T,E,H,T0,ep0,ebd,by dsimp [H];positivity,hH,m.trans kl,floor,actual,?_⟩
  intro σ δ sp dp
  let a:=max 1 x
  have ap:0<a:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ra:τ*r*|a|≤1:=by rw [abs_of_pos ap,←rt];nlinarith only [mul_le_mul_of_nonneg_left hbig (mul_nonneg τp.le rp.le)]
  have rx:τ*r*|x|≤1:=by rw [abs_of_nonneg x0,←rt];nlinarith only [mul_le_mul_of_nonneg_left xh (mul_nonneg τp.le rp.le)]
  have bud:=hd D le_rfl j large rp ra rx
  have lc:16*A'*n*((r*h)^q*(1+T/h)^8)≤1:=by
    have z:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sA (by norm_num:0≤(16:ℝ))) (Nat.cast_nonneg n)) (by positivity :0≤(r*h)^q*(1+T/h)^8)
    exact z.trans l
  have hh:=finite_tangent_error P j hn q3 q4 mom std τ1 rp h1 x0 xh ap (by rwa [abs_of_pos ap]) rt nr bp rn (rn.trans rg.le) r1 gap bud sp T0 dp weak lc s
  have ce: min (1/4) ((n:ℝ)*((1-ρ^2)/8)/(b^2/r^2))=c:=by dsimp [c];congr 1;field_simp;linear_combination (1-ρ^2)*nr
  have tail:survival normal x=Deletion.gaussianTail x:=by
    unfold survival Deletion.gaussianTail;rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one];rfl
  rw [ce,tail] at hh
  exact hh
end SelfNormalized.ScalarTangent
