import SelfNormalized.Section819MaskWidth
import SelfNormalized.Section819MaskScale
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

def maskFactor (κ U V:ℝ):=maskScale (1/κ) V (maskConst κ U)

theorem mask_factor_nn (kp:0<κ) (U V:ℝ) : 0≤maskFactor κ U V:=
  mask_scale_nn _ _ (by positivity)

theorem mask_direction_sqrt [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) {V:ℝ} (tu:|t|≤V*√(logSize n p)) (J:Finset (Fin p)) (o:Orient p):
    |directionSlope P A t J o (gramDiff P x)| ≤
    exp 4^J.card * upperIntersection (factor o A) J t *
      (maskFactor κ U V * √(width (1*(1+J.card)*√(logSize n p))
        (pop (coreIndex J) P) (coreIndex J) x)):=by
  let Q:=law o P
  let F:=factor o A
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation Q j)⁻¹
  let R:=fun i=>F (j i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  let Δ:=raw j (rows o x)-pop j Q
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
  have d1:=logSize_ge_one n p
  have a:=mask_scale J.card d1 tu (one_div_nonneg.mpr kp.le) (maskConst κ U)
  have b:=mask_width_sqrt (rows o x) j (pop j Q) (zero_le_one.trans d1)
  rw [flip_width] at b
  change |orthantSlope (fitDual Q j R) t E (rotateTable o j (gramDiff P x))| ≤ _
  rw [←rotate_diff]
  refine h.trans ?_
  change (fitStd p).real E=upperIntersection F J t at c
  rw [c]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (sqrt_nonneg _))
    (hp.le.trans_eq c)).trans ?_
  have pr:=mask_factor_nn kp U V
  have pp:=hp.le.trans_eq c
  have z:=mul_le_mul_of_nonneg_left b (show 0≤exp 4^J.card *upperIntersection F J t *
    maskFactor κ U V by positivity)
  unfold maskFactor at z ⊢
  unfold Δ
  refine le_trans ?_ (z.trans_eq (mul_assoc ..))
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit
