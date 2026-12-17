import SelfNormalized.Section840ChooseRate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
section
variable [NeZero n] [NeZero p]
def width (k:ℕ) (L ρ:ℝ) :=
  √(208*(k:ℝ)^2*(1+L)^2*((k:ℝ)+1)/cushion (slack ρ)^2)

theorem width_bound (n p k:ℕ) [NeZero n] [NeZero p] (L ρ:ℝ) :
    step n p k L ρ ≤ width k L ρ * logSize n p^2/n := by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  unfold step width
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),div_pow,mul_pow,sq_sqrt (by positivity)]
  simp only [jitterV,NNReal.coe_mk,Motion.jitter]
  let C:=208*(k:ℝ)^2*(1+L)^2*((k:ℝ)+1)/cushion (slack ρ)^2
  have g:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ du (by decide:3≤4))
      (show 0≤C by unfold C;positivity)) (sq_nonneg (n:ℝ))
  unfold C D at g
  convert g using 1 <;> ring

def motionFee (k:ℕ) (κ U W L ρ:ℝ) :=
  4*k*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)*width k L ρ*(1+W)

theorem motion_bound (k:ℕ) (kp:0<κ) (U L ρ:ℝ) (wn:0≤W) (sz:|s|≤W*√(logSize n p)) :
    2*movement k κ U s (step n p k L ρ) ≤ motionFee k κ U W L ρ * rate n p^2 := by
  have d:=logSize_ge_one n p
  have dn:=zero_le_one.trans d
  have z:1+|s|≤(1+W)*logSize n p:=by
    have j:√(logSize n p)≤ logSize n p:=by
      nlinarith only [d,Real.one_le_sqrt.mpr d,sq_sqrt dn]
    linarith only [d,sz,mul_le_mul_of_nonneg_left j wn]
  have e:=mul_le_mul (width_bound n p k L ρ) z (by positivity) (by unfold width;positivity)
  let A:=4*(k:ℝ)*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)
  have q:=mul_le_mul_of_nonneg_left e (show 0≤A by unfold A;positivity)
  unfold A at q
  rw [rate_squared]
  unfold motionFee movement
  convert q using 1 <;> ring

end
namespace Tiny
variable [NeZero n] [NeZero p]

def widthCoeff (L ρ:ℝ):=√(208*(1+L)^2/cushion (slack ρ)^2)
def moveCoeff (κ U W L ρ:ℝ):=
  4*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)*widthCoeff L ρ*(1+W)

theorem width_poly (k:ℕ) (L ρ:ℝ):width k L ρ ≤ widthCoeff L ρ*((k:ℝ)+1)^2:=by
  unfold width widthCoeff
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have t:1≤(k:ℝ)+1:=le_add_of_nonneg_left (Nat.cast_nonneg _)
  have z:(k:ℝ)^2*(k+1)≤(((k:ℝ)+1)^2)^2:=by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
      (by positivity:0≤(k:ℝ)+1)).trans ?_
    rw [←pow_succ,←pow_mul]
    exact pow_le_pow_right₀ t (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z
    (by positivity:0≤208*(1+L)^2/cushion (slack ρ)^2))
  exact le_of_eq (by ring)

theorem step_small (small:4*widthCoeff L ρ*((k:ℝ)+1)^2*(rate n p)^2 ≤ 1) (s:ℝ):
    2*step n p k L ρ≤(1+|s|)/2:=by
  have d:=logSize_ge_one n p
  have z:=pow_le_pow_right₀ d (by decide:2≤3)
  have h:=width_bound n p k L ρ
  have cn:0≤widthCoeff L ρ:=sqrt_nonneg _
  have cmp:=div_le_div_of_nonneg_right
    (mul_le_mul (width_poly k L ρ) z (sq_nonneg _) (by positivity)) (Nat.cast_nonneg n : 0≤(n:ℝ))
  rw [mul_div_assoc (widthCoeff _ _ * _), ←rate_squared] at cmp
  linarith only [small,h.trans cmp,abs_nonneg s]

theorem move_small (kp:0<κ) (wn:0≤W) (sh:|s|≤W*√(logSize n p))
    (small:moveCoeff κ U W L ρ*((k:ℝ)+1)^3*(rate n p)^2≤1):
    movement k κ U s (step n p k L ρ)≤1:=by
  have v:=motion_bound (k:=k) kp U L ρ wn sh
  let G:=2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ
  have gn:0≤G:=by unfold G;positivity
  have h:motionFee k κ U W L ρ ≤moveCoeff κ U W L ρ*((k:ℝ)+1)^3:=by
    have cn:0≤widthCoeff L ρ:=sqrt_nonneg _
    have z:=mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one:(k:ℝ)≤k+1) (show (0:ℝ)≤4 by norm_num)) gn)
      (width_poly k L ρ) (show 0≤width k L ρ from sqrt_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right z (show 0≤1+W by positivity)).trans_eq ?_
    unfold moveCoeff G
    ring
  linarith only [v,(mul_le_mul_of_nonneg_right h (sq_nonneg (rate n p))).trans small]

end Tiny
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
