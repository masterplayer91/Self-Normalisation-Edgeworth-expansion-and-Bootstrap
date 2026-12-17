import SelfNormalized.Section822Explicit
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}

def multiplier (k:ℕ) (K E c L M a κ U:ℝ) :=
  exp 1 * (exp 1*leading c (2*K) E (Motion.price k L M)) *
    (fitIntegral k a + 2*25^6) * geom κ U^k

theorem multiplier_bound (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M)
    (ap:0<a) (up:0<U) (c:ℝ)
    (tiltCap:(jitterV n p k L ρ:ℝ)*contourSize k κ Y ≤ 2) :
    priceOrtho n p k K E c L M a κ U Y ρ ≤ multiplier k K E c L M a κ U*(rate n p)^2 := by
  have q:=costK_nn n p k kn en c ln mn
  have y:0≤ integralK n p k K E c L M a:=by
    unfold integralK fitIntegral fitAbsorb fitRate;positivity
  have g:0≤geom κ U^k:=by unfold geom;positivity
  have t:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show (jitterV n p k L ρ:ℝ)*contourSize k κ Y/2 ≤1 by linarith)) y) g
  refine t.trans_eq ?_
  unfold multiplier integralK costK
  ring

end OrdinaryWildThreeHalves.EvenFit.Signed
