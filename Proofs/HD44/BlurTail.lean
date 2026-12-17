import HD44.BlurScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

theorem blur_lower (loc : Location n p q T) (ku : 1 ≤ (k:ℝ)) (jp : 1 ≤ J)
    (cut : J*T ≤ Dsize n p) : 1 ≤ scaleB n p k J q * (n:ℝ)^2 := by
  have dx := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le dx
  have qp := loc.sp
  have kp := zero_lt_one.trans_le ku
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have jt := one_le_mul_of_one_le_of_one_le jp (one_le_mul_of_one_le_of_one_le ku dx)
  have hp : 0 < heightB n p k J := Real.sqrt_pos.mpr (zero_lt_one.trans_le jt)
  have cost : heightB n p k J * q ≤ (k:ℝ)^100*Dsize n p^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,heightB,Real.sq_sqrt (zero_le_one.trans jt),mul_pow,←pow_mul,←pow_mul]
    refine (mul_le_mul_of_nonneg_left loc.up (zero_le_one.trans jt)).trans ?_
    calc
      _ = (k:ℝ) * (J*T*Dsize n p^2) := by ring
      _ ≤ (k:ℝ)^200 * (Dsize n p*Dsize n p^2) := mul_le_mul
        (le_self_pow₀ ku (by decide)) (mul_le_mul_of_nonneg_right cut (sq_nonneg _))
          (by have tp := zero_lt_one.trans_le loc.Ap
              have jp' := zero_lt_one.trans_le jp
              positivity) (by positivity)
      _ ≤ _ := by
        rw [show Dsize n p*Dsize n p^2 = Dsize n p^3 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ dx (by decide)) (by positivity)
  unfold scaleB blurWidth goalRate
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ qp,
      ←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [cost]

theorem beyond (loc : Location n p q T) (ku : 1 ≤ (k:ℝ)) (jp : 1 ≤ J)
    (out : J*T*(n:ℝ)^2 ≤ y*(√(k:ℝ))^198*(√(Dsize n p))^9) :
    J*((k:ℝ)*Dsize n p) ≤ scaleB n p k J q^2 * y^2 := by
  have dx := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le dx
  have qp := loc.sp
  have kp := zero_lt_one.trans_le ku
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have jt := one_le_mul_of_one_le_of_one_le jp (one_le_mul_of_one_le_of_one_le ku dx)
  have hp : 0 < heightB n p k J := Real.sqrt_pos.mpr (zero_lt_one.trans_le jt)
  have hs : heightB n p k J ^2 = J*((k:ℝ)*Dsize n p) := Real.sq_sqrt (zero_le_one.trans jt)
  have tu := loc.Ap
  have qs : q ≤ T*√(Dsize n p) := by
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans tu) (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt dp.le]
    exact loc.up.trans (mul_le_mul_of_nonneg_right (by nlinarith) dp.le)
  have h : heightB n p k J ≤ scaleB n p k J q*y := by
    unfold scaleB
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,←sq,hs,blurWidth,div_mul_eq_mul_div,
      le_div_iff₀ qp,goalRate,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [show (√(k:ℝ))^198 = ((√(k:ℝ))^2)^99 by ring,Real.sq_sqrt kp.le] at out
    have a := mul_le_mul_of_nonneg_right out
      (show 0 ≤ (k:ℝ)*Dsize n p*√(Dsize n p) by positivity)
    rw [show y*(k:ℝ)^99*(√(Dsize n p))^9*(k*Dsize n p*√(Dsize n p)) =
      y*(k:ℝ)^100*Dsize n p*((√(Dsize n p))^2)^5 by ring,Real.sq_sqrt dp.le] at a
    linarith only [a,mul_le_mul_of_nonneg_left qs
      (show 0 ≤ J*((k:ℝ)*Dsize n p)*(n:ℝ)^2 from
        mul_nonneg (zero_le_one.trans jt) (sq_nonneg _))]
  rw [←hs,←mul_pow]
  exact pow_le_pow_left₀ hp.le h 2

end Cubic
end Uniform
end HD44.Six
