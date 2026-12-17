import SelfNormalized.Section819MaskSquare
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open WildOrthantGeometry (gaussianOrthantMass gaussian_orthant_log_cost gaussianMass_pos_one)
def maskConst (κ U:ℝ):=1/κ+|log (√(π/((1/U)/2)))|

theorem mask_log (H : Matrix (Fin k) (Fin k) ℝ) (kp : 0 < κ) (up : 0 < U)
    (lo : ∀ z, (1/U)*energy z ≤ bil H z z) (hi : ∀ z,bil H z z ≤ (1/κ)*energy z)
    (t:ℝ):
    let q:=1+|t|
    q^2*(1/κ)/2-q*(q*(1+k)*maskConst κ U)≤log (gaussianOrthantMass H (flatCut t)):=by
  let q:=1+|t|
  let b:=log (√(π/((1/U)/2)))
  have q1:1≤q^2:=one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have g:=gaussian_orthant_log_cost H (T:=|t|) (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le)
    lo hi (flatCut t) (fun _ => le_rfl)
  have u:b≤q^2*|b|:=(le_abs_self b).trans (le_mul_of_one_le_left (abs_nonneg _) q1)
  change -_ ≤ (k:ℝ)*((1/κ)*q^2/2+b) at g
  change q^2*(1/κ)/2-q*(q*(1+k)*(1/κ+|b|))≤_
  refine le_trans ?_ (neg_le.mp g)
  have w:=mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)
  rw [show q^2*(1/κ)/2-q*(q*(1+k)*(1/κ+|b|)) = -((k:ℝ)*((1/κ)*q^2/2)+k*(q^2*|b|)) - (q^2*(1/κ)/2 + (k:ℝ)*q^2*(1/κ)/2 + q^2*|b|) by ring, mul_add (k:ℝ) _ b]
  exact (sub_le_self _ (by positivity)).trans (neg_le_neg (add_le_add le_rfl w))

end OrdinaryWildThreeHalves.EvenFit
