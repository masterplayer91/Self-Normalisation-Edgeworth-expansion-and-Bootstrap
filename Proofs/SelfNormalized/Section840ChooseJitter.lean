import SelfNormalized.Section840ChooseRate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit
def fitVariance (D : ℝ) : ℝ≥0 := ⟨exp (-(4*D)),exp_nonneg _⟩

theorem fit_variance_pos (D : ℝ) : 0 < fitVariance D :=
  show 0 < exp (-(4*D)) from exp_pos _

theorem fit_high_integral (k : ℕ) {D : ℝ} (dn : 0 ≤ D) :
    fitIntegral k ((fitVariance D : ℝ)/2) ≤ 25^6 * exp ((24+2*k)*D) := by
  let v := (fitVariance D:ℝ)
  have vp : 0 < v := exp_pos _
  have e : v*exp (4*D) = 1 := by
    change exp (-(4*D))*exp (4*D) = 1
    rw [←exp_add,neg_add_cancel,exp_zero]
  have u : 1 ≤ exp (4*D) := one_le_exp (by positivity)
  have vp2 : 1+12/(v/2) ≤ 25*exp (4*D) := by
    rw [show 12/(v/2) = 24*exp (4*D) by
      apply (div_eq_iff (by positivity : v/2 ≠ 0)).mpr
      linarith only [e]]
    linarith
  have h : π / fitRate (v/2) ≤ exp (4*D) := by
    apply (div_le_iff₀ (by unfold fitRate; positivity : 0 < fitRate (v/2))).mpr
    rw [show exp (4*D) * fitRate (v/2) = π^2 by unfold fitRate;linarith only [congrArg (fun t => t*π^2) e]]
    nlinarith [Real.two_le_pi]
  have low := pow_le_pow_left₀ (by positivity) vp2 6
  have high := Real.rpow_le_rpow (by unfold fitRate; positivity) h (by positivity : 0 ≤ (k:ℝ)/2)
  refine (mul_le_mul low high (by unfold fitRate;positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, ←Real.exp_nat_mul,←Real.exp_mul,mul_assoc,←Real.exp_add]
  congr 2
  norm_num;ring

namespace Motion
variable {k n p:ℕ} {D a v T:ℝ}
def major (a v T:ℝ) (n:ℕ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  fitDelta a (√n) ξ * exp (-(2*π^2*v*‖ξ‖^2)) +
    exp (-(v/4*T^2))*fitGauss (v/4) ξ

theorem high_tail (vp:0<v) (ξ:EuclideanSpace ℝ (Fin k)) (lt:T<√(energy (fitFreq ξ))) (tn:0≤T) :
    (1+energy (fitFreq ξ))^6 * exp (-(2*π^2*v*‖ξ‖^2)) ≤
      exp (-(v/4*T^2))*fitGauss (v/4) ξ:=by
  let E:=energy (fitFreq ξ)
  have ep:0≤E:=sum_nonneg fun _ _=>sq_nonneg _
  have t2:T^2≤E:=(pow_le_pow_left₀ tn lt.le 2).trans_eq (sq_sqrt ep)
  have ex:2*π^2*v*‖ξ‖^2=v/4*E+v/4*E:=by unfold E;rw [fit_energy];ring
  have vp':0<v/4:=by positivity
  have lo:=fit_absorb vp' ep
  rw [ex,neg_add,exp_add,mul_left_comm]
  have q:=exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left t2 vp'.le))
  refine mul_le_mul q (lo.trans_eq ?_) (by positivity) (exp_nonneg _)
  unfold E fitGauss fitRate
  rw [fit_energy,mul_assoc (v/4/2)]

def priceL1 (n k:ℕ) (a v T:ℝ) := fitCost k a v (√n) + exp (-(v/4*T^2))*fitIntegral k (v/4)

theorem major_integral {a:ℝ} (ap:0<a) (vp:0<v) (T:ℝ) (n k:ℕ):
    Integrable (major (k:=k) a v T n) ∧
      (∫ξ:EuclideanSpace ℝ (Fin k),major a v T n ξ)≤priceL1 n k a v T := by
  obtain ⟨gi,ge⟩:=fit_gauss_integral k (by positivity:0<v/4)
  obtain ⟨di,de⟩:=fit_delta_L1 k ap vp (√n)
  have h:=gi.const_mul (exp (-(v/4*T^2)))
  refine ⟨di.add h,?_⟩
  unfold major priceL1
  rw [integral_add di h,integral_const_mul,ge]
  exact add_le_add de le_rfl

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

#print axioms major_integral
#print axioms price_le
#print axioms jitter_floor
end Motion
end OrdinaryWildThreeHalves.EvenFit
