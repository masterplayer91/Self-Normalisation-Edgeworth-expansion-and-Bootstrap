import SelfNormalized.Section839Columns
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

open Response
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ}
theorem triple_local (w:Response.Window V E κ q s (Response.cap κ q k) μ)
    (u:Fin k→Fin k→Fin k→ℝ) (hu:∀i j l, |u i j l|≤1) :
    |∑a,∑j,∑l,tensor V s E a j l * u a j l| ≤ Response.price κ q 3 * (Response.weight^k*μ):=by
  have hp:=w.hp
  have kp:=w.kp
  have qn:0≤q:=zero_le_one.trans w.hq
  have bn:0≤Response.cap κ q k:=qn.trans w.qb
  have le:(k:ℝ)≤1+k:=by linarith
  refine le_trans (b:=(k:ℝ)*(k*(k*(18900*Response.cap κ q k^3*μ*(1+(k:ℝ))^6)))) ?_ ?_
  · apply Response.sum_uniform;intro a
    apply Response.sum_uniform;intro j
    apply Response.sum_uniform;intro l
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu a j l)).trans (w.tensor a j l)
  refine le_trans (b:=(1+k)*((1+k)*((1+k)*(20000*Response.cap κ q k^3*μ*(1+(k:ℝ))^6)))) ?_ ?_
  · gcongr <;> norm_num
  · unfold Response.cap Response.price
    refine le_trans (b:=20000*(q*(1+1/κ))^3*((1+(k:ℝ))^12*μ)) (le_of_eq (by ring)) ?_
    have := Response.pay_poly k 12 le_rfl
    gcongr

theorem local_scale (h:0<r) (u:0≤l) (x:ℝ) (he:l*|x| ≤ r):
    |l/r*x| ≤ 1:=by
  rw [abs_mul,abs_of_nonneg (div_nonneg u h.le),div_mul_eq_mul_div]
  exact (div_le_one h).mpr he

theorem restore (h:0<r) (u:0<l) {x:ℝ} (he:|l/r*x|≤a*l*t):
    |x|≤a*r*t:=by
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤l/r),div_mul_eq_mul_div] at he
  apply le_of_mul_le_mul_left _ u
  exact ((div_le_iff₀ h).mp he).trans_eq (by ring)

theorem scaled_layers [NeZero p] (w:Response.Window V E κ (Response.height η p) s (Response.cap κ (Response.height η p) k) μ)
    (rp:0<r) (u:Fin k→Fin k→Fin k→ℝ) (v:Fin k→ℝ) (Δ:Table k)
    (hu:∀i j l, (√(logSize 1 p))^3*|u i j l|≤r)
    (hv:∀i, logSize 1 p*|v i|≤r) (hd:∀i j, logSize 1 p*|Δ i j|≤r):
    |∑a,∑j,∑l,tensor V s E a j l * u a j l| ≤ Response.price κ (Response.factor η) 3*r*(Response.weight^k*μ) ∧
    |leg V E v|≤Response.price κ (Response.factor η) 2*r*(Response.weight^k*μ) ∧
    |orthantSlope V s E Δ|≤Response.price κ (Response.factor η) 2*r*(Response.weight^k*μ):=by
  let l:=logSize 1 p
  have lp:0<l:=zero_lt_one.trans_le (logSize_ge_one ..)
  have eq (m:ℕ):Response.price κ (Response.height η p) m = Response.price κ (Response.factor η) m * (√l)^m:=by
    unfold Response.price Response.height l
    rw [mul_right_comm (Response.factor η) _ _,mul_pow (Response.factor η * _),mul_assoc]
  have eq2:Response.price κ (Response.height η p) 2 = Response.price κ (Response.factor η) 2 * l:=by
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
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
