import SelfNormalized.Section821LipSlope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

def lipFactor (κ U:ℝ) := 6 * shellConst κ U * shellCost κ
theorem lip_factor_pos (kp:0<κ) (U:ℝ) : 0<lipFactor κ U :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (shell_one kp U))) (shell_cost_pos kp)

theorem direction_lipschitz [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (b:∀i j,|X i j|≤1) (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|≤B) (rs:r≤s) (st:s≤t) (J:Finset (Fin p)) (o:Orient p):
    |directionSlope P A t J o X - directionSlope P A s J o X| ≤
     exp (fitShift κ U)^J.card * upperIntersection (factor o A) J r *
      ((1+J.card:ℝ)^2*(J.card:ℝ)^2) * (lipFactor κ U * B^3 * (t-s)):=by
  let Q:=law o P
  let F:=factor o A
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation Q j)⁻¹
  let R:Matrix (Fin J.card) (Fin p) ℝ:=fun i=>F (j i)
  let Δ:=rotateTable o j X
  have d:=rotated o P data
  have f:=factor_ok o fac
  have sp:=population_block_inverse_spectrum Q d kp up j
  have ff: R*R.transpose=blockPopulation Q j:=by ext i l;exact f (j i) (j l)
  have en:=fit_dual_energy d kp up R j (fun i l=>f (j i) (j l))
  have hd(i l): |∑a,fitDual Q j R i a*R l a|≤1:=by
    unfold fitDual
    rw [fit_dual R (blockPopulation Q j) H (fun i l=>f (j i) (j l)) sp.2.1]
    split_ifs <;> simp
  obtain ⟨he,hf⟩:=shell_tilt R _ ff sp.1 kp up (fun z=>(sp.2.2.2 z).1)
    (fun z=>(sp.2.2.2 z).2) hb hr hs rs st
  have h:=shell_slope_diff hb he hf en hd Δ kp ht st
  have m0:0≤exp (fitShift κ U)^J.card*gaussianOrthantMass H (flatCut r):=mul_nonneg
    (by positivity) (gaussianMass_pos_one H (one_div_pos.mpr up)
      (fun z=>(sp.2.2.2 z).1) (flatCut r)).1.le
  have aux:=zero_le_one.trans (shell_ge J.card kp U hb)
  have zz:0≤3*shellRate J.card κ U B*((J.card:ℝ)^2+J.card)*(shellCost κ*B^2):=by
    have :=shell_cost_pos kp;positivity
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rotate_energy X b o j) zz) m0) (sub_nonneg.mpr st)).trans_eq ?_)
  rw [population_intersection_precision Q d kp up F f]
  unfold lipFactor shellRate
  change _ = exp (fitShift κ U)^J.card*gaussianOrthantMass H (flatCut r)*_*_
  ring

def lipWeight (A:Matrix (Fin p) (Fin p) ℝ) (r κ U B:ℝ) (J:Finset (Fin p)) :=
  weight A r (exp (fitShift κ U)) J * ((1+J.card:ℝ)^2*(J.card:ℝ)^2) * (lipFactor κ U * B^3)
theorem lip_weight_nn (A:Matrix (Fin p) (Fin p) ℝ) (r:ℝ) (kp:0<κ)
    (U:ℝ) (bn:0≤B) (J:Finset (Fin p)):0≤lipWeight A r κ U B J:=by
  have :=lip_factor_pos kp U
  exact mul_nonneg (mul_nonneg (weight_nn (exp_pos _).le _ _ _) (by positivity)) (by positivity)

theorem layer_lipschitz [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (b:∀i j,|X i j|≤1) (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|≤B) (rs:r≤s) (st:s≤t) (J:Finset (Fin p)):
    |layerSlope P A univ t J X - layerSlope P A univ s J X| ≤
      lipWeight A r κ U B J * (t-s):=by
  by_cases ne:J=∅
  · simp only [layerSlope,if_pos ne,LinearMap.zero_apply,sub_self,abs_zero]
    exact mul_nonneg (lip_weight_nn A r kp U (by linarith) J) (sub_nonneg.mpr st)
  simp only [layerSlope,if_neg ne,if_pos (Finset.subset_univ J),LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul,←mul_sub,←sum_sub_distrib,abs_mul,
    abs_of_pos (by positivity:0<(2:ℝ)^J.card/2^p)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun o _=>direction_lipschitz data kp up A fac X b hb hr hs ht rs st J o))
    (by positivity)).trans_eq ?_
  unfold lipWeight weight avg
  simp only [mul_pow,←sum_div,←mul_sum,←sum_mul]
  ring

theorem response_lipschitz (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s t:ℝ) (m:ℕ) (X:Table p):
    |responseSlope P A univ t m X-responseSlope P A univ s m X| ≤
      ∑J:Finset (Fin p), |layerSlope P A univ t J X-layerSlope P A univ s J X|:=by
  let f:=fun J=> |layerSlope P A univ t J X-layerSlope P A univ s J X|
  simp only [responseSlope,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    ←sum_sub_distrib,←mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have a: (∑i∈range m, ∑J∈(univ:Finset (Fin p)).powersetCard i,f J)≤∑J,f J:=by
    have eq(i:ℕ):(univ:Finset (Fin p)).powersetCard i=
        (univ:Finset (Finset (Fin p))).filter (fun J=>J.card=i):=by ext J;simp
    simp_rw [eq];rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>abs_nonneg _)
  apply le_trans _ a
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_sum_le_sum_abs ..

end OrdinaryWildThreeHalves.EvenFit
