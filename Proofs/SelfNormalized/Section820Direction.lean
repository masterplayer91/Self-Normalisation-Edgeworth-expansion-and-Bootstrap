import SelfNormalized.Section819Unmask
import SelfNormalized.Section819MaskSum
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

theorem rotate_energy (X:Table p) (b:∀i j,|X i j|≤1) (o:Orient p) (j:Fin k→Fin p) :
    √(total (rotateTable o j X)) ≤ k:=by
  refine sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩
  have q: (∑_i:Fin k,∑_l:Fin k,(1:ℝ))=(k:ℝ)^2:=by simp [sq]
  refine le_trans ?_ q.le
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro l _
  change (pm (o (j i))*pm (o (j l))*X (j i) (j l))^2 ≤ 1
  rw [←sq_abs,abs_mul,abs_mul,pm_abs,pm_abs,one_mul,one_mul]
  exact pow_le_one₀ (abs_nonneg _) (b _ _)

theorem direction_energy [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (b:∀i j,|X i j|≤1) {V:ℝ} (tu:|t|≤V*√(logSize 1 p)) (J:Finset (Fin p)) (o:Orient p):
    |directionSlope P A t J o X| ≤
    exp 4^J.card * upperIntersection (factor o A) J t *
      (maskFactor κ U V * logSize 1 p * J.card):=by
  let Q:=law o P
  let F:=factor o A
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation Q j)⁻¹
  let R:=fun i=>F (j i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  let Δ:=rotateTable o j X
  have d:=rotated o P data
  have f:=factor_ok o fac
  have sp:=population_block_inverse_spectrum Q d kp up j
  have c:=(ordinary_Gaussian d F f J t)
  have e:(fitStd p).real E=gaussianOrthantMass H (flatCut t):=by
    rw [population_intersection_precision Q d kp up F f] at c;exact c
  have hp:0<(fitStd p).real E:=e.symm ▸
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut t)).1
  have g:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) t
  rw [←e] at g
  have en:=fit_dual_energy d kp up R j (fun i l=>f (j i) (j l))
  have pn:0≤maskConst κ U:=by unfold maskConst; positivity
  have h:=mask_orthant (L:=1/κ) (b:=(1+|t|)*(1+J.card)*maskConst κ U)
    t (le_add_of_nonneg_right (abs_nonneg t)) (by positivity) (by positivity) E hp g (fitDual Q j R) en Δ
  have d1:=logSize_ge_one 1 p
  have a:=mask_scale J.card d1 tu (one_div_nonneg.mpr kp.le) (maskConst κ U)
  have e₀:=rotate_energy X b o j
  change |orthantSlope (fitDual Q j R) t E Δ| ≤ _
  refine h.trans ?_
  change (fitStd p).real E=upperIntersection F J t at c
  rw [c]
  have pn₀:=mask_factor_nn kp U V
  have dp:=zero_le_one.trans d1
  have zz:0≤exp 4^J.card*(maskFactor κ U V * logSize 1 p):=by positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul a e₀ (sqrt_nonneg _) zz) (hp.le.trans_eq c)).trans_eq ?_
  unfold maskFactor
  ring

end OrdinaryWildThreeHalves.EvenFit
