import SelfNormalized.Section839Split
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

open Response (cap)
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ}

theorem short_window [NeZero n] [NeZero p] (kp:0<κ)
    (en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ)
    (dd:1≤D) (ed:D=logSize n p) (qo:1≤q) (hi:|t|≤q*√D)
    (mp:(1/(p:ℝ))^k/(n:ℝ)≤μ) (hm:(fitStd p).real E≤μ):
    Response.Window V E κ (q*√D) t (cap κ (q*√D) k) μ:=by
  have pp : (0:ℝ)<p:=by exact_mod_cast NeZero.pos p
  have np : (0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have pr:0<(1/(p:ℝ))^k/(n:ℝ):=by positivity
  have kn:=Nat.cast_nonneg (α:=ℝ) k
  have qp:=zero_lt_one.trans_le qo
  have hq:1≤q*√D:=one_le_mul_of_one_le_of_one_le qo (by simpa using sqrt_le_sqrt dd)
  have qn:=zero_le_one.trans hq
  have kk:0≤1/κ:=by positivity
  have lo:1/κ≤1+1/κ:=by linarith
  have qb:q*√D≤cap κ (q*√D) k:=by
    unfold cap
    calc q*√D=q*√D*1*1:=by ring
         _ ≤ _ := by gcongr <;> linarith
  have ib:1/κ≤cap κ (q*√D) k:=by
    unfold cap
    calc 1/κ=1*(1/κ)*1:=by ring
         _ ≤ _ := by gcongr <;> linarith
  refine ⟨kp,hq,hi,qb,ib,pr.trans_le mp,hm,?_,en⟩
  refine le_trans ?_ (Real.log_le_log pr mp)
  unfold cap
  rw [Real.log_div (by positivity) np.ne', Real.log_pow,Real.log_div one_ne_zero pp.ne',Real.log_one]
  have g:D≤(q*√D)^2:=by
    rw [mul_pow,sq_sqrt (zero_le_one.trans dd)]
    exact le_mul_of_one_le_left (zero_le_one.trans dd) (one_le_pow₀ qo)
  have a:Real.log p≤D:=by rw [ed,logSize];linarith only [log_natCast_nonneg n]
  have b:Real.log n≤D:=by rw [ed,logSize];linarith only [log_natCast_nonneg p]
  linarith only [mul_le_mul_of_nonneg_left (a.trans g) kn,b.trans g,
      mul_nonneg (sq_nonneg (q*√D)) kk,mul_nonneg (mul_nonneg (sq_nonneg (q*√D)) kk) kn]

theorem reserve_bound [NeZero p] (l:ℝ) (F:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p)):
    (1/(p:ℝ))^J.card≤joint (padded F l) J:=by
  exact (le_add_of_nonneg_left (show 0≤upperIntersection F J l by exact measureReal_nonneg)).trans
    (padded_joint F l J)

theorem split_floor [NeZero n] [NeZero p] (J:Finset (Fin p)) (l:ℝ)
    (F:Matrix (Fin p) (Fin p) ℝ) (qo:1≤q) (lo:logSize n p^3/n≤z):
    (1/(p:ℝ))^J.card/(n:ℝ)≤(q*√z)*joint (padded F l) J:=by
  have dd:=logSize_ge_one n p
  have d:1/(n:ℝ)≤z:=(div_le_div_of_nonneg_right (one_le_pow₀ dd) (Nat.cast_nonneg _)).trans lo
  have dn:0≤1/(n:ℝ):=by positivity
  have u:1/(n:ℝ)≤1:=one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast NeZero.pos n) |>.trans_eq
    (by norm_num)
  have le:1/(n:ℝ)≤√z:=le_sqrt_of_sq_le ((by nlinarith : (1/(n:ℝ))^2≤1/n).trans d)
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul (le.trans (le_mul_of_one_le_left (sqrt_nonneg _) qo))
    (reserve_bound l F J) (by positivity) (mul_nonneg (zero_le_one.trans qo) (sqrt_nonneg _))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
