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
end OrdinaryWildThreeHalves.EvenFit.Signed
