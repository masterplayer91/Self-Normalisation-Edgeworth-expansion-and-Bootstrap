import SelfNormalized.Section839IntPopMatch
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

variable [NeZero n]

/-- At the actual scale d=√(l/n), replacing the score covariance by its
quadratic projection costs order l²/n and preserves the signed cubic term. -/
theorem movedLevel_estimate (law:dataClass P M κ K) (mn:0≤M)
    (hl:0<l) (size:mass (linearArray n P F s f⁻¹) ≤ √l) (τ:ℝ) :
    let W:=fittedWeights n P F s f⁻¹ l hl size
    let A:=responseScale n P F s l
    let Y:=Strip.rowScore P W τ (√(l/(n:ℝ)))
    |movedLevel n P F s (A*l/f) Y - calibrationLevel n P F s f⁻¹| ≤
      A * factor τ * (6*M+M+M) * (l^2/n) := by
  intro W A Y
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have sn:=sqrt_pos.mpr np
  have h:=(movedShift_integral law mn hl size τ (√(l/(n:ℝ)))).2
  unfold movedLevel calibrationLevel
  rw [add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_pos sn]
  refine (div_le_div_of_nonneg_right h sn.le).trans_eq ?_
  rw [abs_of_nonneg (sqrt_nonneg _),Real.sqrt_div hl.le]
  change (A*l*√l*(factor τ*(√l/√n*(6*M+M+M))))/√n = _
  field_simp
  <;> ring_nf
  <;> rw [sq_sqrt hl.le]
  <;> ring

namespace Response
def covCost (M κ K η c B:ℝ) :=
  normCost κ K η * (2+B^4) * (6*M+M+M) * stretch κ K η c ^ 4

theorem covCost_nn (mn:0≤M) (kn:0<κ) : 0 ≤ covCost M κ K η c B := by
  have := norm_positive kn K η
  unfold covCost
  positivity

variable [NeZero p] {ν:ProbabilityMeasure ℝ}

/-- Class-uniform calibration at the exact scales from calibrated_coverage.
The anchor is the same a and the score uses the same fourth moment. -/
theorem Calibrated.moved_anchor (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (wt:boundedWeights ν B)
    (l₀:0<stretch κ K η c ^ 2 * logSize 1 p)
    (size:mass (linearArray n P F s f⁻¹) ≤ √(stretch κ K η c ^ 2 * logSize 1 p)) :
    let l:=stretch κ K η c ^ 2 * logSize 1 p
    let W:=fittedWeights n P F s f⁻¹ l l₀ size
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    |movedLevel n P F s g Y - a| ≤ covCost M κ K η c B * (logSize n p^2/n) := by
  intro l W g Y
  obtain ⟨_,rp,rd,_,_,_,_,_,_,asize,_,_⟩:=w.normalizations
  have tp:Calibration.factor (fourth ν) ≤ 2+B^4:=add_le_add le_rfl (fourth_cap wt)
  have kp:=w.cen.kp
  have nn:=norm_positive kp K η
  have sp:=responseScale_pos n P F s l
  have ft:=factor_pos (fourth ν)
  rw [← w.level]
  refine (movedLevel_estimate w.cen.law mn l₀ size (fourth ν)).trans ?_
  have ll : l^2/n ≤ stretch κ K η c^4*(logSize n p^2/n) := by
    unfold l
    rw [mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide,←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le rd 2) (by positivity : 0 ≤ stretch κ K η c ^ 4)) (Nat.cast_nonneg _)
  unfold covCost
  rw [mul_assoc _ (stretch κ K η c^4)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul asize tp ft.le nn.le)
    (by positivity)) ll (by positivity) (by positivity)
#print axioms Calibrated.moved_anchor
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
