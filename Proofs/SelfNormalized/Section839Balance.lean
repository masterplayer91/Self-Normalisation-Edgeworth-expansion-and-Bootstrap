import SelfNormalized.Section839Remainder
import SelfNormalized.Section839Uniform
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

open Response (stretch covCost retainedCost)
open Base
set_option maxHeartbeats 6500000

def populationResidual [NeZero p] (n:ℕ) (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) (ν:ProbabilityMeasure ℝ) (s f l r z:ℝ)
    (lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l):=
  let W:=fittedWeights n P F s f⁻¹ l lp sz
  let g:=responseScale n P F s l*l/f
  let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
  localRemainder P F n s g r z Y

def cost (M κ K η c B z r:ℝ):=
  |retainedCost M κ K η c B z 0 r|+|covCost M κ K η c B|

theorem balance [NeZero n] [NeZero p]
    (w:Calibrated n P F M κ K η c a s f) (mn:0≤M) (wt:boundedWeights ν B)
    (small:hdRate n p ≤ 1) (zp:0<z) (rp:0<r):
    let l:=stretch κ K η c^2*logSize 1 p
    ∀(lp:0<l) (sz:mass (linearArray n P F s f⁻¹)≤√l),
    movedError P F ν n s f l lp sz ≤ cost M κ K η c B z r*hdRate n p +
      errorCost K η z * populationResidual n P F ν s f l r z lp sz:=by
  intro l lp sz
  let W:=fittedWeights n P F s f⁻¹ l lp sz
  let g:=responseScale n P F s l*l/f
  let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
  let e:=localRemainder P F n s g r z Y
  let R:=hdRate n p
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have rn:0<R:=by unfold R hdRate;positivity
  have en:0≤e:=remainder_nn ..
  have fe:=w.population_retained mn wt lp sz small zp.le (show 0≤e/R by positivity) rp
  have f₀:|(sample P n).real {x:Rows n p|maximum .upper x+g*empirical Y x≤s}-a|≤
      retainedCost M κ K η c B z (e/R) r * R:=by
    apply fe
    intro J nj jm
    change jointError P F n s g r Y J≤e/R*R*_
    rw [div_mul_cancel₀ _ rn.ne']
    exact joint_le _ _ _ _ _ _ zp _ nj jm
  rw [retained_scale rn] at f₀
  have b₀:=w.moved_anchor mn wt lp sz
  have d₀:logSize n p^2/n≤R:=div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (logSize_ge_one n p) (by decide)) (Nat.cast_nonneg _)
  have h:=b₀.trans (mul_le_mul (le_abs_self _) d₀ (by positivity) (abs_nonneg _))
  have c₀:=mul_le_mul_of_nonneg_right (le_abs_self (retainedCost M κ K η c B z 0 r)) rn.le
  change |(sample P n).real {x:Rows n p|maximum .upper x+g*empirical Y x≤s}-
    movedLevel n P F s g Y|≤cost M κ K η c B z r * R+errorCost K η z * e
  change |movedLevel n P F s g Y-a|≤|covCost M κ K η c B| * R at h
  refine (abs_sub_le _ a _).trans ?_
  rw [abs_sub_comm a,cost]
  linarith only [h,c₀,f₀]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
