import SelfNormalized.Section838FouModel
import SelfNormalized.Section839Signed
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.One.Refit (density approximation density_mem)
open Response (double_price shellEvent)
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ}
variable {I:Fin k ↪ Fin p}
theorem scaled_D (dd:1≤D) (w:Response.Window V E κ ((q*√D)) s (Response.cap κ ((q*√D)) k) μ)
    (rp:0<r) (u:Fin k→Fin k→Fin k→ℝ) (v:Fin k→ℝ) (Δ:Table k)
    (hu:∀i j l, (√D)^3*|u i j l|≤r)
    (hv:∀i, D*|v i|≤r) (hd:∀i j, D*|Δ i j|≤r):
    |∑a,∑j,∑l,tensor V s E a j l * u a j l| ≤ Response.price κ (q) 3*r*(Response.weight^k*μ) ∧
    |leg V E v|≤Response.price κ (q) 2*r*(Response.weight^k*μ) ∧
    |orthantSlope V s E Δ|≤Response.price κ (q) 2*r*(Response.weight^k*μ):=by
  let l:=D
  have lp:0<l:=zero_lt_one.trans_le dd
  have eq (m:ℕ):Response.price κ ((q*√D)) m = Response.price κ (q) m * (√l)^m:=by
    unfold Response.price l
    rw [mul_right_comm (q) _ _,mul_pow (q * _),mul_assoc]
  have eq2:Response.price κ ((q*√D)) 2 = Response.price κ (q) 2 * l:=by
    rw [eq,sq_sqrt lp.le]
  have t:=double_price w.kp w.hq w.hp k
  rw [eq2] at t
  refine ⟨restore rp (show 0<(√l)^3 by positivity) ?_,restore rp lp ?_,restore rp lp ?_⟩
  · rw [←eq]
    have x:=triple_local w (fun i j a=>(√l)^3/r*u i j a)
      (fun i j a=>local_scale rp (by positivity) _ (hu i j a))
    simp only [mul_sum]
    simp only [mul_left_comm _ ((√l)^3/r) _] at x
    exact x
  · have x:=w.leg_abs (fun i=>l/r*v i) (fun i=>local_scale rp lp.le _ (hv i))
    have t':=le_trans (le_add_of_nonneg_right (by have:=w.hp;positivity)) t
    refine le_trans (b:=|leg V E (fun i=>l/r*v i)|) (le_of_eq ?_) (x.trans t')
    simp only [leg,mul_sum,mul_assoc]
  · rw [←smul_eq_mul,←map_smul]
    exact (w.slope _ (fun i j=>local_scale rp lp.le (Δ i j) (hd i j))).trans t

def rem (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (I:Fin k ↪ Fin p) (y:Rows n p) (s β:ℝ) (ν:ProbabilityMeasure ℝ)
    (V:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)):ℝ:=
  (∫w in E,density P F I y t s β ν V w ∂fitStd p)-(fitStd p).real E

theorem rem_split (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (I:Fin k ↪ Fin p) (y:Rows n p) (s β:ℝ) (ν:ProbabilityMeasure ℝ)
    (V:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)):
    rem P F I y s β ν V t E =
      (∑i,∑j,∑u,tensor V t E i j u*(∑a,c3 y (I i) (I j) (I u) a)) +
      orthantSlope V t E (extract I (gramDiff P y)) +
      leg V E (fun j=>∑i,centeredDesign id y i (I j)*rowPay P F y s β ν i):=by
  have ec : EvenFit.One.Refit.coeff P F I y s β ν =
      fun i j => centeredDesign I y i j*rowPay P F y s β ν i := by
    funext i j
    exact mul_assoc _ _ _
  let Δ:=EvenFit.raw I y-pop I P
  let u:=EvenFit.One.fitSigned V Δ t I y
  have int : IntegrableOn u E (fitStd p) :=
    ((EvenFit.One.fit_signed_mem ..).integrable (by norm_num)).integrableOn
  unfold rem density
  rw [ec,integrate_move V E (centeredDesign I y) (rowPay P F y s β ν) u int,←leg_pay]
  unfold u Δ
  rw [signed_split,skew_identity]
  have d : extract I (gramDiff P y)=EvenFit.raw I y-pop I P:=rfl
  rw [d]
  have e (i:Fin n):centeredDesign I y i=(fun j=>centeredDesign id y i (I j)):=rfl
  simp_rw [e]
  ring

theorem density_time (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (I:Fin k ↪ Fin p) (y:Rows n p) (s β:ℝ) (ν:ProbabilityMeasure ℝ)
    (V:Fin k→Vec p) (t:ℝ) (w:Vec p):
    let g:=fun r=>density P F I y r s β ν V w
    g t-g 0=t*(g 1-g 0):=by
  intro g
  let Δ:=EvenFit.raw I y-pop I P
  have l:=Response.slope_time V Δ t w
  unfold fitSlope Δ at l
  have sk:=Finset.sum_congr (s₁:=univ) rfl
    (fun i _=>Response.skew_time V (centeredDesign I y i) t w)
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib] at sk
  unfold g density EvenFit.One.fitSigned
  linarith only [l,sk]

theorem rem_time [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (I:Fin k ↪ Fin p) (y:Rows n p) (s β:ℝ) (ν:ProbabilityMeasure ℝ)
    (V:Fin k→Vec p) (t u:ℝ) (E:Set (Vec p)):
    let g:=fun r=>rem P F I y s β ν V r E
    g t-g u=(t-u)*(g 1-g 0):=by
  intro g
  have a (v:ℝ):=Response.linear_time (fun r=>density P F I y r s β ν V) v E
    (density_time P F I y s β ν V v) (fun r=>(density_mem P F I y r s β ν V).integrable (by norm_num))
  unfold g rem
  rw [a t,a u];ring
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
