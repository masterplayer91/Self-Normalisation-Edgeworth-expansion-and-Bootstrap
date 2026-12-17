import SelfNormalized.Section819MaskDirection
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

def maskZ (κ U:ℝ):=exp 4*exp (fitShift κ U)
theorem maskZ_nn (κ U:ℝ):0≤maskZ κ U:=by unfold maskZ;positivity

theorem mask_layer_sqrt [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V s:ℝ} (tu:|t|≤V*√(logSize n p))
    (st:|min s t-s| * (1+|s|) ≤ 1) (c:ℝ) (J:Finset (Fin p)):
    |layerSlope P A (keepColumns c x) t J (gramDiff P x)-
      layerSlope P A Finset.univ t J (gramDiff P x)| ≤
    maskFactor κ U V * (weight A s (maskZ κ U) J *
      ((if J⊆keepColumns c x then (0:ℝ) else 1)*√(
      width (1*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x))):=by
  have pn:=mask_factor_nn kp U V
  have wn:=weight_nn (maskZ_nn κ U) A s J
  let W:=width (1*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x
  have wp:0≤W:=width_nn ..
  by_cases same:layerSlope P A (keepColumns c x) t J=layerSlope P A Finset.univ t J
  · rw [same,sub_self,abs_zero]
    exact mul_nonneg pn (mul_nonneg wn (mul_nonneg (by split <;>simp) (sqrt_nonneg _)))
  have ne:J≠∅:=by intro eq;apply same;simp [layerSlope,eq]
  have miss:¬J⊆keepColumns c x:=by intro sub;apply same;simp [layerSlope,sub]
  rw [layerSlope,if_neg ne,if_neg miss,layerSlope,if_neg ne,if_pos (Finset.subset_univ J),
    LinearMap.zero_apply,zero_sub,abs_neg,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^J.card/2^p)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  unfold weight avg
  rw [div_mul_eq_mul_div,mul_sum,div_mul_eq_mul_div,←mul_div_assoc,sum_mul,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro o _
  let Q:=law o P
  let F:=factor o A
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation Q j)⁻¹
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection F J t ≤ upperIntersection F J (min s t) :=
    measureReal_mono (fun _ hx i hi => (min_le_right _ _).trans_lt (hx i hi)) (measure_ne_top _ _)
  have sp:=population_block_inverse_spectrum Q (rotated o P data) kp up j
  have ge : upperIntersection F J (min s t) ≤ exp (fitShift κ U)^J.card*upperIntersection F J s := by
    rw [population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac),
      population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac)]
    exact fit_shift_mass H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) st
  have b:=mask_direction_sqrt data kp up A fac x tu J o
  have d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gm.trans ge)
    (by positivity:0≤exp 4^J.card)) (mul_nonneg pn (sqrt_nonneg W))
  refine (mul_le_mul_of_nonneg_left (b.trans d) (by positivity:0≤(2:ℝ)^J.card)).trans_eq ?_
  unfold W F maskZ
  simp only [mul_pow,if_neg miss];ring

theorem mask_layer [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V s:ℝ} (tu:|t|≤V*√(logSize n p))
    (st:|min s t-s| * (1+|s|) ≤ 1) (c:ℝ) (J:Finset (Fin p)):
    |layerSlope P A (keepColumns c x) t J (gramDiff P x)-
      layerSlope P A Finset.univ t J (gramDiff P x)| ≤
    maskFactor κ U V * (weight A s (maskZ κ U) J *
      ((if J⊆keepColumns c x then (0:ℝ) else 1)+
      width (1*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x)):=by
  have pn:=mask_factor_nn kp U V
  have wn:=weight_nn (maskZ_nn κ U) A s J
  let W:=width (1*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x
  have wp:0≤W:=width_nn ..
  refine (mask_layer_sqrt data kp up A fac x tu st c J).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ wn) pn)
  change _ * √W ≤ _ + W
  split
  · simpa using wp
  · rw [one_mul]; nlinarith [sq_sqrt wp,sq_nonneg (1-√W)]

end OrdinaryWildThreeHalves.EvenFit
