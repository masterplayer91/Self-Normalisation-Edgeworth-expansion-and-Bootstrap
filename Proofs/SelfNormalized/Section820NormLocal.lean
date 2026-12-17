import SelfNormalized.Section820Layer
import SelfNormalized.Section820Adaptive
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

theorem layer_near_price [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (b:∀i j,|X i j|≤1) {V s:ℝ} (tu:|t|≤V*√(logSize 1 p))
    (st:|min s t-s| * (1+|s|) ≤ 1) (J:Finset (Fin p)):
    |layerSlope P A Finset.univ t J X| ≤
    maskFactor κ U V * logSize 1 p * (weight A s (maskZ κ U) J * J.card):=by
  have pn:=mask_factor_nn kp U V
  have dp:=zero_le_one.trans (logSize_ge_one 1 p)
  have wn:=weight_nn (maskZ_nn κ U) A s J
  by_cases ne:J=∅
  · rw [layerSlope,if_pos ne,LinearMap.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg pn dp) (mul_nonneg wn (Nat.cast_nonneg J.card))
  rw [layerSlope,if_neg ne,if_pos (Finset.subset_univ J),LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^J.card/2^p)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  unfold weight avg
  rw [div_mul_eq_mul_div,mul_sum,div_mul_eq_mul_div,←mul_div_assoc,sum_mul,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro o _
  have a:=direction_energy data kp up A fac X b tu J o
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
  have d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gm.trans ge)
    (by positivity:0≤exp 4^J.card)) (mul_nonneg (mul_nonneg pn dp) (Nat.cast_nonneg J.card))
  refine (mul_le_mul_of_nonneg_left (a.trans d) (by positivity:0≤(2:ℝ)^J.card)).trans_eq ?_
  unfold F maskZ
  simp only [mul_pow];ring

theorem layer_away (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (J:Finset (Fin p)) (i j:Fin p) (away:¬(i∈J ∧ j∈J)):
    layerSlope P A univ t J (matrixUnit i j)=0:=by
  have a(o:Orient p):rotateTable o (coreIndex J) (matrixUnit i j)=0:=by
    ext u v
    change pm (o (coreIndex J u))*pm (o (coreIndex J v))*
      matrixUnit i j (coreIndex J u) (coreIndex J v)=0
    unfold matrixUnit
    split_ifs with h g
    · exact False.elim (away ⟨h.symm ▸ J.orderEmbOfFin_mem rfl u,g.symm ▸ J.orderEmbOfFin_mem rfl v⟩)
    · rw [mul_zero]
    · rw [mul_zero]
  have b(o:Orient p):directionSlope P A t J o (matrixUnit i j)=0:=by
    simp [directionSlope,a]
  unfold layerSlope
  split_ifs <;> simp [LinearMap.sum_apply,b]

end OrdinaryWildThreeHalves.EvenFit
