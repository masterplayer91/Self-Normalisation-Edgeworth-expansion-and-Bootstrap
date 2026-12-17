import SelfNormalized.Section820Direction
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

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

theorem layer_energy [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (b:∀i j,|X i j|≤1) {V:ℝ} (tu:|t|≤V*√(logSize 1 p))
    (J:Finset (Fin p)):
    |layerSlope P A Finset.univ t J X| ≤
    maskFactor κ U V * logSize 1 p * (weight A t (exp 4) J * (1+J.card)^9):=by
  have pn:=mask_factor_nn kp U V
  have dp:=zero_le_one.trans (logSize_ge_one 1 p)
  have wn:=weight_nn (exp_pos 4).le A t J
  have le:(J.card:ℝ) ≤ (1+(J.card:ℝ))^9:=by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤1+J.card by simp) (show 1≤9 by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le wn)
    (mul_nonneg pn dp))
  by_cases ne:J=∅
  · rw [layerSlope,if_pos ne,LinearMap.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg pn dp) (mul_nonneg wn (Nat.cast_nonneg _))
  rw [layerSlope,if_neg ne,if_pos (Finset.subset_univ J),LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^J.card/2^p)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  unfold weight avg
  rw [div_mul_eq_mul_div,mul_sum,div_mul_eq_mul_div,←mul_div_assoc,sum_mul,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro o _
  have a:=direction_energy data kp up A fac X b tu J o
  refine (mul_le_mul_of_nonneg_left a (by positivity:0≤(2:ℝ)^J.card)).trans_eq ?_
  ring

theorem response_energy [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (central:curve A t∈Icc η (1-η))
    (X:Table p) (b:∀i j,|X i j|≤1) {V:ℝ} (tu:|t|≤V*√(logSize 1 p)) (m:ℕ):
    |responseSlope P A Finset.univ t m X| ≤
      maskFactor κ U V * logSize 1 p * sumBudget U η (exp 4):=by
  have z(J:Finset (Fin p)):layerSlope P A ∅ t J=0:=by
    by_cases h:J=∅ <;>simp [layerSlope,h]
  have y:responseSlope P A ∅ t m=0:=by simp [responseSlope,z]
  have a:=mask_response P A ∅ t m X
  simp only [y,z,LinearMap.zero_apply,zero_sub,abs_neg] at a
  refine a.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weight_bound data fac up ep (exp_pos 4).le central)
    (mul_nonneg (mask_factor_nn kp U V) (zero_le_one.trans (logSize_ge_one 1 p))))
  rw [mul_sum]
  exact sum_le_sum fun J _=>layer_energy data kp up A fac X b tu J

end OrdinaryWildThreeHalves.EvenFit
