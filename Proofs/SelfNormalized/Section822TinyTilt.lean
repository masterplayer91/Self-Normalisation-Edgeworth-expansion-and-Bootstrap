import SelfNormalized.Section822Budget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open Section813 Motion
set_option maxHeartbeats 2400000
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {n p k:ℕ} {a L W u r b ρ κ U s:ℝ}

namespace Tiny
variable [NeZero n] [NeZero p]

def tiltCoeff (L ρ κ W:ℝ):=
  208*(1+L)^2/cushion (slack ρ)^2*((1/κ)/κ*(W+1)^2+1)

theorem tilt_small (kp:0<κ)
    (small:tiltCoeff L ρ κ W*((k:ℝ)+1)^3*(rate n p)^2 ≤ 1):
    (jitterV n p k L ρ:ℝ)*contourSize k κ ((W+1)*√(logSize n p)) ≤ 2:=by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have nu:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let F:=208*(1+L)^2/cushion (slack ρ)^2
  let G:=(1/κ)/κ*(W+1)^2
  have fn:0≤F:=by unfold F;positivity
  have gn:0≤G:=by unfold G;positivity
  have h: (jitterV n p k L ρ:ℝ)*contourSize k κ ((W+1)*√D) =
      F*(G*D+1)*(k:ℝ)^3*D^2/(n:ℝ)^2:=by
    simp only [jitterV,NNReal.coe_mk,Motion.jitter,contourSize,mul_pow,sq_sqrt dn]
    unfold F G D
    ring
  refine h.le.trans ?_
  have z:G*D+1 ≤ (G+1)*D:=by linarith only [du]
  have h1:=mul_le_mul
    (mul_le_mul_of_nonneg_left z fn)
    (pow_le_pow_left₀ (Nat.cast_nonneg k : 0≤(k:ℝ)) (le_add_of_nonneg_right zero_le_one) 3)
    (by positivity) (by positivity)
  have z2:(n:ℝ)≤(n:ℝ)^2:=by rw [sq];exact le_mul_of_one_le_right np.le nu
  have h2:=div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (sq_nonneg D)) np z2
  refine h2.trans ?_
  rw [rate_squared] at small
  change tiltCoeff L ρ κ W * ((k:ℝ)+1)^3 * (D^3/n) ≤1 at small
  change _ ≤ (2:ℝ)
  refine le_trans ?_ (small.trans (by norm_num : (1:ℝ)≤2))
  change _ ≤ F*(G+1)*_ * _
  exact le_of_eq (by ring)

end Tiny
end OrdinaryWildThreeHalves.EvenFit.Signed
