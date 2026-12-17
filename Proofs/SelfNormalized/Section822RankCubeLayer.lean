import SelfNormalized.Section822RankCubeBill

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



theorem cube_layer_bound [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (rn:0≤r) (rt:r≤t) (J:Finset (Fin p))
    (x:Rows n p) {h:ℝ} (hn:0≤h) (hu:h≤1):
    h*|randomLayer P A x t J-upperIntersection A J t| ≤
    Trilinear.price κ U L*√(logSize n p)^3*(cubePart A r J*(2*h^2)+
      weight A r (exp 7) J*(1+J.card)^3*cubeBlock P J x):=by
  have pn:=Trilinear.price_nn kp U L
  have wn:=weight_nn (exp_nonneg 7) A r J
  by_cases ne:J=∅
  · letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
    have a:upperIntersection A J t=1:=by simp [upperIntersection,ne,exceed]
    subst J; simp [randomLayer,cubePart,cubeBlock,a]
  simp only [randomLayer,if_neg ne,Trilinear.skew_identity]
  rw [ordinary_Gaussian data A fac J t,add_sub_cancel_left]
  let Y:=Trilinear.price κ U L * √(logSize n p)^3 * (weight A r (exp 7) J*(1+J.card)^3)
  let e:=fun i j l=>cubeEntry P x (coreIndex J i) (coreIndex J j) (coreIndex J l)
  refine le_trans ?_ (b:=Y*(∑i:Fin J.card,∑j:Fin J.card,∑l:Fin J.card,(2*h^2+e i j l))) ?_
  · rw [←abs_of_nonneg hn,←abs_mul,mul_sum,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro i _
    rw [mul_sum,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
    rw [mul_sum,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro l _
    rw [mul_left_comm,abs_mul,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul (Trilinear.tensor_weight data kp up A fac tu rn rt J i j l)
      (cube_entry data x _ _ _ h hn hu) (by positivity) (by unfold Y;positivity)
  · simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold Y e cubePart cubeBlock
    exact le_of_eq (by ring)

theorem random_base_scaled [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (tu:|t|≤L*√(logSize n p)) (rt:r≤t)
    (x:Rows n p) {h:ℝ} (hn:0≤h) (hu:h≤1):
    h*|randomBase P A x t-affinePartial (fun J=>upperIntersection A J t) (truncOrder (rate n p))| ≤
    Trilinear.price κ U L*√(logSize n p)^3*(sumBudget U η (exp 7)*(2*h^2)+cubeBill P A r x):=by
  have pn:=Trilinear.price_nn kp U L
  refine (mul_le_mul_of_nonneg_left (partial_bound _ _ _) hn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (cube_part_bound data up ep A fac cent) (by positivity))
      le_rfl) (by positivity))
  rw [cubeBill,sum_mul,←sum_add_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun J _=>cube_layer_bound data kp up A fac tu (radius_nonneg A ep cent) rt J x hn hu

end OrdinaryWildThreeHalves.EvenFit.One
