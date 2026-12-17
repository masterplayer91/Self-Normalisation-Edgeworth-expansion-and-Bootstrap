import SelfNormalized.Section840ChooseBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves
theorem rate_sqrt_form {n p:ℕ} [NeZero n] [NeZero p] :
    rate n p=logSize n p*sqrt (logSize n p)/sqrt (n:ℝ):=by
  unfold rate
  congr 1
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (lt_of_lt_of_le zero_lt_one (logSize_ge_one n p)),Real.rpow_one,Real.sqrt_eq_rpow]

/-- Uniform upper bound on the actual Bonferroni order, including when n=1. -/
theorem order_dimension_bound (n p:ℕ) [NeZero n] [NeZero p] (small:rate n p≤1):
    1≤(truncOrder (rate n p):ℝ) ∧ (truncOrder (rate n p):ℝ)≤5*(1+log n):=by
  let r:=rate n p
  let D:=logSize n p
  have D1:1≤D:=logSize_ge_one n p
  have Dp:0<D:=lt_of_lt_of_le zero_lt_one D1
  have nn:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have np:0<(n:ℝ):=lt_of_lt_of_le zero_lt_one nn
  have rp:0<r:=div_pos (rpow_pos_of_pos Dp _) (sqrt_pos.mpr np)
  have yid:log (exp 1/r)=1-log r:=by rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp]
  have y1:1≤log (exp 1/r):=by rw [yid];linarith [Real.log_nonpos rp.le small]
  have one:1≤truncOrder r:=Nat.one_le_ceil_iff.mpr (by linarith)
  constructor
  · exact_mod_cast one
  · have base:1≤D^(3/2:ℝ):=Real.one_le_rpow D1 (by norm_num)
    have sr:1≤sqrt n*r:=by
      change 1≤sqrt (n:ℝ)*(D^(3/2:ℝ)/sqrt n)
      rw [mul_div_cancel₀ _ (sqrt_pos.mpr np).ne']
      exact base
    have ns:sqrt (n:ℝ)≤n:=by nlinarith only [sq_sqrt np.le,show 0≤sqrt (n:ℝ) from sqrt_nonneg _,mul_nonneg np.le (sub_nonneg.mpr nn),nn,sq_nonneg ((n:ℝ)-sqrt n)]
    have nr:1≤(n:ℝ)*r:=sr.trans (mul_le_mul_of_nonneg_right ns rp.le)
    have lognr:=Real.log_nonneg nr
    rw [Real.log_mul np.ne' rp.ne'] at lognr
    have ceil:=Nat.ceil_lt_add_one (show 0≤4*log (exp 1/r) by linarith)
    change (⌈4*log (exp 1/r)⌉₊:ℝ)≤_
    have ln:=Real.log_nonneg nn
    rw [yid] at ceil ⊢
    linarith

namespace TwoSided
theorem positive_rate (n p:ℕ) [NeZero n] [NeZero p] : 0<rate n p :=
  div_pos (rpow_pos_of_pos (zero_lt_one.trans_le (logSize_ge_one n p)) _)
    (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
end TwoSided
namespace EvenFit.Motion
variable {n k:ℕ} {L ρ T:ℝ}
def var (n k:ℕ) (L ρ D:ℝ):ℝ≥0 :=
    ⟨jitter n k L ρ D,by unfold jitter;positivity⟩

theorem var_pos [NeZero n] [NeZero k] (dp:0<T) (ln:0≤L) (ru:ρ<1) :
    var n k L ρ T≠0:=by
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have t:0<jitter n k L ρ T:=by unfold jitter;positivity
  exact (show 0<var n k L ρ T from t).ne'

def noiseCost (k:ℕ) (v:ℝ≥0) (d:ℝ) := k*2*exp (-d^2/(2*(v:ℝ)))
end EvenFit.Motion
end OrdinaryWildThreeHalves
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
variable [NeZero n] [NeZero p]
theorem noise_step [NeZero k] (ln:0≤L) (rn:0≤ρ) (ru:ρ<1):
    2*noiseCost k (jitterV n p k L ρ) (step n p k L ρ) =
      4*k*exp (-(((k:ℝ)+1)*logSize n p)) := by
  let v:=jitterV n p k L ρ
  have dn:=zero_lt_one.trans_le (logSize_ge_one n p)
  have vp:v≠0:=var_pos dn ln (slack_range rn ru).2
  have u:0<(jitterV n p k L ρ:ℝ):=NNReal.coe_pos.mpr (pos_of_ne_zero vp)
  unfold noiseCost step
  rw [sq_sqrt (by positivity),show -(2*(jitterV n p k L ρ:ℝ)*(k+1)*logSize n p) /
      (2*(jitterV n p k L ρ:ℝ)) = -(((k:ℝ)+1)*logSize n p) by field_simp;ring]
  ring

theorem loss_bound (n p:ℕ) [NeZero n] [NeZero p] (J:Finset (Fin p)) :
    loss J.card (logSize n p) ≤ 5*(rate n p)^2 * (exp (logSize n p)^J.card)⁻¹ := by
  let D:=logSize n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have k0:(J.card:ℝ)≤p:=by exact_mod_cast (J.card_le_univ.trans (Fintype.card_fin p).le)
  have de:exp D = exp 1*n*p:=by
    unfold D logSize;rw [exp_add,exp_add,exp_log np,exp_log (zero_lt_one.trans_le pp)]
  have g:(4*J.card+1:ℝ)*exp (-D) ≤ 5*(rate n p)^2:=by
    rw [Real.exp_neg,←div_eq_mul_inv,rate_squared]
    have l:1≤(logSize n p)^3:=one_le_pow₀ (logSize_ge_one n p)
    have q: (4*J.card+1:ℝ)≤5*p:=by linarith
    have e:n*(p:ℝ)≤exp D:=by
      rw [de];exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left np.le
        (one_le_exp (by norm_num))) (by linarith)
    have pp0:0<(p:ℝ):=by linarith
    refine (div_le_div₀ (by positivity) q (by positivity) e).trans ?_
    have a:5*(p:ℝ)/(n*p)=5*(1/(n:ℝ)):=by field_simp;ring
    rw [a]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l np.le) (by norm_num)
  unfold loss
  rw [show -(((J.card:ℝ)+1)*logSize n p) = -D - J.card*D by unfold D;ring,
    Real.exp_sub,exp_nat_mul,div_eq_mul_inv,←mul_assoc]
  exact mul_le_mul_of_nonneg_right g (by positivity)

end OrdinaryWildThreeHalves.EvenFit.Signed
