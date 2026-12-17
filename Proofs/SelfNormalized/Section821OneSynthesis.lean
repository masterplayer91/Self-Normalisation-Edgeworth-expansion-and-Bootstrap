import SelfNormalized.Section821OneCoefficients
import SelfNormalized.Section821OneLinear
import SelfNormalized.Section821OneThirdBill

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)

namespace Trilinear

theorem layer_distance [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (x:Rows n p) (J:Finset (Fin p)):
    |randomLayer P A x t J-populationLayer n P A t J|≤
    price κ U L*√(logSize n p)^3*(weight A s (exp 7) J*(1+J.card)^3*thirdBlock P J x):=by
  by_cases h:J=∅
  · subst J; simp [randomLayer,populationLayer,thirdBlock]
  simp only [randomLayer,populationLayer,if_neg h,skew_identity,
    add_sub_add_left_eq_sub,←sum_sub_distrib,←mul_sub]
  rw [←mul_assoc,thirdBlock,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro i _
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro l _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (tensor_weight data kp up A fac tu sn st J i j l) (abs_nonneg _)

def error (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (κ U L s:ℝ) (x:Rows n p):=
  price κ U L*√(logSize n p)^3*thirdBill P A s x

/-- One width covers all radii, even after the shift by an arbitrary
Gram correction which can depend on the radius. -/
theorem base_distance [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t) (x:Rows n p):
    |randomBase P A x t-populationBase n P A t|≤error P A κ U L s x:=by
  refine (partial_bound _ _ _).trans ?_
  rw [error,thirdBill,mul_sum]
  exact sum_le_sum fun J _=>layer_distance data kp up A fac tu sn st x J

variable {M₆ η:ℝ}

def priceBoth (κ U L η M M₆ B:ℝ):=
  price κ U L*sumBudget U η (exp 7)*(originalCost M M₆+jointCost M M₆ B)

theorem price_both_nn (kp:0<κ) (mn:0≤M) (U L η M₆ B:ℝ):
    0≤priceBoth κ U L η M M₆ B:=by
  have :=price_nn kp U L
  unfold priceBoth sumBudget jointCost originalCost;positivity

theorem population_error [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (wt:weightClass ν B) (match3:Matches ν) (data:dataClass6 P M κ U M₆)
    (kp:0<κ) (up:0<U) (mn:0≤M) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>error P A κ U L s z.1 + error P A κ U L s (resample z.1 z.2))
      (priceBoth κ U L η M M₆ B*(√(logSize n p)^3/n)):=by
  have fn:=mul_nonneg (price_nn kp U L) (pow_nonneg (sqrt_nonneg (logSize n p)) 3)
  have i:=third_total data.1 up ep A fac cent (sample P n) (x:=id)
    (show 0≤originalCost M M₆/n by unfold originalCost;positivity)
    (third_charge data)
  have j:=third_total data.1 up ep A fac cent ((sample P n).prod (sample ν n))
    (x:=fun z=>resample z.1 z.2)
    (show 0≤jointCost M M₆ B/n by unfold jointCost originalCost;positivity)
    (third_refit_charge wt match3 data)
  have f:=(lift_charge (sample ν n) (i.mul fn)).add (j.mul fn)
  exact ⟨f.meas,f.nn,f.int,f.est.trans_eq (by unfold priceBoth;ring)⟩

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
