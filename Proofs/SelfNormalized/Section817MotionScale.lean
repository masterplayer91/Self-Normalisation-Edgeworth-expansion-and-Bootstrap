import SelfNormalized.Section817MotionL1
import SelfNormalized.Section817FitCost
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {D a v T:ℝ}

theorem monotone_integral {x y:ℝ} (xp:0<x) (le:x≤y) (k:ℕ) :
    fitIntegral k y ≤ fitIntegral k x := by
  have yp:=xp.trans_le le
  have lp:0<fitRate x:=by unfold fitRate;positivity
  have lr:fitRate x≤fitRate y:=by unfold fitRate;gcongr
  have l:1+12/y≤1+12/x:=by gcongr
  unfold fitIntegral fitAbsorb
  have yp':=lp.trans_le lr
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) l _)
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left pi_pos.le lp lr) (by positivity))
    (by positivity) (by positivity)

theorem cost_tail (dn:0≤D) (kp:1≤k) {x R:ℝ}
    (xp:(fitVariance D:ℝ)/2≤x) (hx:26*k*D≤R) :
    exp (-R)*fitIntegral k x ≤ 25^6 := by
  have hk:1≤(k:ℝ):=by exact_mod_cast kp
  have lp:0<(fitVariance D:ℝ)/2:=half_pos (exp_pos _)
  have t:=(monotone_integral lp xp k).trans (fit_high_integral k dn)
  refine (mul_le_mul_of_nonneg_left t (exp_nonneg _)).trans ?_
  rw [mul_left_comm,←exp_add]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (by linarith only [hx,mul_le_mul_of_nonneg_right hk dn]))

theorem price_le (dn:0≤D) (kp:1≤k)
    (low:2*(fitVariance D:ℝ)≤v) (bulk:26*k*D≤a*n)
    (high:26*k*D≤v/4*T^2) :
    priceL1 n k a v T ≤ fitIntegral k a + 2*25^6 := by
  have e:0<(fitVariance D:ℝ):=exp_pos _
  have l:=cost_tail dn kp (by linarith:(fitVariance D:ℝ)/2≤v/2) bulk
  have h:=cost_tail dn kp (by linarith:(fitVariance D:ℝ)/2≤v/4) high
  unfold priceL1 fitCost
  rw [sq_sqrt (Nat.cast_nonneg n)]
  linarith

def jitter (n k:ℕ) (L ρ D:ℝ):=
    104*(k:ℝ)^2*D^2*(1+L)^2/(cushion ρ^2*(n:ℝ)^2)
def cutoff (n k:ℕ) (L ρ D:ℝ):=
    cushion ρ*n/(√(k:ℝ)*√D*(1+L))

theorem jitter_eq [NeZero n] [NeZero k] {ρ L:ℝ} (dp:0<D) (ln:0≤L) (ru:ρ<1):
    jitter n k L ρ D/4 * cutoff n k L ρ D^2=26*(k:ℝ)*D := by
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have cp:0<cushion ρ:=by unfold cushion;linarith
  unfold jitter cutoff
  rw [div_pow,mul_pow (√(k:ℝ)*√D),mul_pow (√(k:ℝ)) (√D),sq_sqrt kp.le,sq_sqrt dp.le]
  field_simp
  ring

theorem jitter_floor [NeZero n] [NeZero k] {ρ L:ℝ} (dn:1≤D) (ln:0≤L)
    (rn:0≤ρ) (ru:ρ<1) (nd:log n≤D):
    2*(fitVariance D:ℝ) ≤ jitter n k L ρ D := by
  have kp:1≤(k:ℝ):=by exact_mod_cast NeZero.pos k
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have cn:cushion ρ≤1:=by unfold cushion;linarith
  have l:exp (-(4*D))≤((n:ℝ)^2)⁻¹:=by
    rw [show (n:ℝ)^2=exp (2*log n) by rw [two_mul,exp_add,exp_log np];ring,←exp_neg]
    apply exp_le_exp.mpr;linarith
  change 2*exp (-(4*D))≤_
  refine (mul_le_mul_of_nonneg_left l (by norm_num: (0:ℝ)≤2)).trans ?_
  rw [←div_eq_mul_inv,jitter,←div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity:0<cushion ρ^2)).mpr ?_) (by positivity)
  have t:=(one_le_pow₀ (n:=2) (show 1≤1+L by linarith))
  have y:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) kp) (one_le_pow₀ (n:=2) dn)
  have u:=one_le_mul_of_one_le_of_one_le y t
  linarith only [pow_le_one₀ cp.le cn (n:=2),u]


open SelfNormalized.Specification (projectedGap)
variable {m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s:ℝ} {h:Vec p→ℝ}

theorem jitter_window [NeZero k] [NeZero n] [NeZero p] (ln:0≤L) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n):
    window k n p L b ρ (cutoff n k L ρ (logSize n p)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have cp:0<cushion ρ:=by unfold cushion;linarith
  refine ⟨fit,le_of_eq ?_⟩
  unfold cutoff;field_simp

/-- The low-frequency comparison is integrated on the entire Fourier
space. The variance is explicit and the constant is independent of n,p. -/
theorem full_integral [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ) (sc:Score P h L)
    (J:Fin k ↪ Fin p) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p)):
    let v:=jitter n k L ρ (logSize n p)
    Integrable (residual n P h J s v) ∧
      (∫ξ,residual n P h J s v ξ) ≤ 4*amount n p k W L M*
        (fitIntegral k (contraction b ρ/2) + 2*25^6) := by
  intro v
  have kp:=NeZero.pos k
  have dp:=logSize_ge_one n p
  have dp':=zero_lt_one.trans_le dp
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have nd:log n≤logSize n p:=by
    have pl:=log_nonneg (by exact_mod_cast NeZero.pos p : (1:ℝ)≤p)
    unfold logSize;linarith
  have f:=jitter_floor (n:=n) (k:=k) dp ln rn ru nd
  have vp:0<v:=lt_of_lt_of_le (by unfold fitVariance;simp;positivity) f
  have w:=jitter_window ln ru fit
  have tn:0≤cutoff n k L ρ (logSize n p):=by unfold cutoff;positivity
  have price:=price_le dp'.le kp f bulk (jitter_eq dp' ln ru).symm.le
  obtain ⟨i,e⟩:=integrated nn data cr sc J kp km bp rn ru w wo ln mn sh tn vp
  exact ⟨i,e.trans (mul_le_mul_of_nonneg_left price (mul_nonneg (by norm_num)
    (amount_nn k wo ln mn)))⟩

end OrdinaryWildThreeHalves.EvenFit.Motion
