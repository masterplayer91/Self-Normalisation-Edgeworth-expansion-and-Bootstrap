import SelfNormalized.Section822RankGaussian

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



variable {M₆:ℝ}

open Trilinear (price price_nn tensor_weight)

theorem population_layer_bound [NeZero n] [NeZero p]
    (data:dataClass6 P M κ U M₆) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (rn:0≤r) (rt:r≤t) (J:Finset (Fin p)):
    |populationLayer n P A t J-upperIntersection A J t| ≤
    Trilinear.price κ U L*√M₆*rate n p*(weight A r (exp 7) J*(1+J.card)^9):=by
  have pn:=Trilinear.price_nn kp U L
  have wn:=weight_nn (exp_nonneg 7) A r J
  have rp:=positive_rate n p
  by_cases ne:J=∅
  · letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
    have a:upperIntersection A J t=1:=by simp [upperIntersection,ne,exceed]
    rw [populationLayer,if_pos ne,a,sub_self,abs_zero];positivity
  simp only [populationLayer,if_neg ne]
  rw [ordinary_Gaussian data.1 A fac J t,add_sub_cancel_left]
  let Y:=Trilinear.price κ U L * √(logSize n p)^3 * (weight A r (exp 7) J*(1+J.card)^3)
  refine le_trans ?_ (b:=(∑_:Fin J.card,∑_:Fin J.card,∑_:Fin J.card, Y*(√M₆/√n))) ?_
  · apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro i _
    apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
    apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro l _
    rw [abs_mul,abs_div,abs_of_nonneg (sqrt_nonneg (n:ℝ))]
    exact mul_le_mul (tensor_weight data.1 kp up A fac tu rn rt J i j l)
      (div_le_div_of_nonneg_right (Section813.popTriple_abs data _ _ _) (sqrt_nonneg _))
      (by positivity) (by unfold Y;positivity)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have pow:(1+J.card:ℝ)^3*(J.card:ℝ)^3≤(1+J.card:ℝ)^9:=by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (le_add_of_nonneg_left zero_le_one) 3) (by positivity)).trans ?_
      rw [←pow_add];exact pow_le_pow_right₀ (by simp) (by decide)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow wn)
      (by positivity))
    rw [←root_rate];unfold Y;exact le_of_eq (by ring)

def populationPrice (κ U L M₆ η:ℝ):=
  Trilinear.price κ U L*√M₆*sumBudget U η (exp 7) + terminalPrice U η

theorem population_distance [NeZero n] [NeZero p]
    (data:dataClass6 P M κ U M₆) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t) (ru:rate n p≤1):
    |populationBase n P A t - gaussianMaxCDF A t|≤populationPrice κ U L M₆ η*rate n p:=by
  rw [populationPrice,add_mul,mul_right_comm _ (sumBudget ..)]
  refine (abs_sub_le ..).trans (add_le_add ?_ (partial_gaussian data.1 up ep A fac cent rt ru))
  have pn:=Trilinear.price_nn kp U L
  have rp:=positive_rate n p
  refine (partial_bound _ _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weight_bound data.1 fac up ep (exp_nonneg 7) cent) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun J _=>population_layer_bound data kp up A fac tu (radius_nonneg A ep cent) rt J

end OrdinaryWildThreeHalves.EvenFit.One
