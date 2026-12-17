import SelfNormalized.Section821OneProjected
import SelfNormalized.Section819FixedSquare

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
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {η:ℝ}

theorem gram_layer_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (D:Table p) (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t) (J:Finset (Fin p)):
    |gramLayer P A t J D| ≤ maskFactor κ U L * logSize n p *
      (weight A s (exp 4) J * √(total (extract (coreIndex J) D))):=by
  have d1:=logSize_ge_one n p
  have nn:=mask_factor_nn kp U L
  have dn:=zero_le_one.trans d1
  have wn:=weight_nn (exp_nonneg 4) A s J
  by_cases ne:J=∅
  · rw [gramLayer,if_pos ne,LinearMap.zero_apply,abs_zero]
    exact mul_nonneg (mul_nonneg nn dn) (mul_nonneg wn (sqrt_nonneg _))
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P j)⁻¹
  let R:=fun i=>A (j i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  let Δ:=extract j D
  have sp:=population_block_inverse_spectrum P data kp up j
  have c:(fitStd p).real E=upperIntersection A J t:=ordinary_Gaussian data A fac J t
  have e:(fitStd p).real E=gaussianOrthantMass H (flatCut t):=by
    rw [population_intersection_precision P data kp up A fac J t] at c;exact c
  have hp:0<(fitStd p).real E:=e.symm ▸
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut t)).1
  have g:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) t
  rw [←e] at g
  have en:=fit_dual_energy data kp up R j (fun i l=>fac (j i) (j l))
  have pn:0≤maskConst κ U:=by unfold maskConst; positivity
  have h:=mask_orthant (L:=1/κ) (b:=(1+|t|)*(1+J.card)*maskConst κ U)
    t (le_add_of_nonneg_right (abs_nonneg t)) (by positivity) (by positivity) E hp g (fitDual P j R) en Δ
  have a:=mask_scale J.card d1 tu (one_div_nonneg.mpr kp.le) (maskConst κ U)
  rw [gramLayer,if_neg ne];rw [c] at h
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection A J t ≤ upperIntersection A J s :=
    measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
  have u:=(mul_le_mul_of_nonneg_left gm (show 0≤exp 4^J.card by positivity)).trans
    (weight_upper (exp_nonneg _) sn A J)
  have z:=mul_le_mul_of_nonneg_right u (sqrt_nonneg (total Δ))
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (sqrt_nonneg _))
    (hp.le.trans_eq c)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (mul_nonneg nn dn))
  change exp 4 ^ J.card*(maskScale (1/κ) L (maskConst κ U)*logSize n p)*√(total Δ)*upperIntersection A J t ≤
    maskFactor κ U L*logSize n p*(exp 4^J.card*upperIntersection A J t*√(total Δ))
  unfold maskFactor;exact le_of_eq (by ring)
def gramBudget (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (D:Table p):=
  ∑J:Finset (Fin p),weight A s (exp 4) J * total (extract (coreIndex J) D)

theorem gram_squared [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (D:Table p) (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (cent:curve A s∈Icc η (1-η)):
    (gramResponse n P A t D)^2 ≤
      ((maskFactor κ U L * logSize n p)^2*sumBudget U η (exp 4))*gramBudget A s D:=by
  let w:=weight A s (exp 4)
  let y:=fun J:Finset (Fin p)=>total (extract (coreIndex J) D)
  have wn(J):0≤w J:=weight_nn (exp_nonneg 4) ..
  have yn(J):0≤y J:=total_nn ..
  have e:|gramResponse n P A t D|≤maskFactor κ U L*logSize n p*∑J,w J*√(y J):=by
    have r:=partial_bound (fun J=>gramLayer P A t J D) (fun _=>0) (truncOrder (rate n p))
    simp only [affinePartial,affineLayer,sum_const_zero,mul_zero,sub_zero] at r
    simp only [gramResponse,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [mul_sum]
    exact r.trans (sum_le_sum fun J _=>gram_layer_bound data kp up A fac D tu sn st J)
  have b:∑J,w J ≤sumBudget U η (exp 4):=by
    apply le_trans _ (weight_bound data fac up ep (exp_nonneg 4) cent)
    exact sum_le_sum fun J _=>le_mul_of_one_le_right (wn J)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have r:=pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow] at r
  rw [mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left ((sum_weight_square w y wn yn).trans
    (mul_le_mul_of_nonneg_right b (sum_nonneg fun j _=>mul_nonneg (wn j) (yn j)))) (sq_nonneg _))

theorem gram_budget_charge [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
    {D:Ω→Table p} {R:ℝ} (rn:0≤R)
    (g:∀i j,Charge μ (fun u=>D u i j^2) R):
    Charge μ (fun u=>gramBudget A s (D u)) (sumBudget U η (exp 4)*R):=by
  let W:=weight A s (exp 4)
  let F:=fun (J:Finset (Fin p)) (u:Ω)=>W J*total (extract (coreIndex J) (D u))
  have w(J):0≤W J:=weight_nn (exp_nonneg 4) A s J
  have z(J:Finset (Fin p)):Charge μ (F J) (W J*(J.card*(J.card*R))):=by
    let h:=coreIndex J
    let e:=fun i j u=>D u (h i) (h j)^2
    have a(i):Charge μ (fun u=>∑j,e i j u) (J.card*R):=
      sum_charge (f:=fun j=>e i j) (fun j=>g (h i) (h j))
    exact (sum_charge (f:=fun i u=>∑j,e i j u) a).mul (w J)
  change Charge μ (fun u=>∑J,F J u) _
  refine ⟨Finset.measurable_sum _ (fun J _=>(z J).meas),fun u=>sum_nonneg
    (fun J _=>(z J).nn _),integrable_finset_sum _ (fun J _=>(z J).int),?_⟩
  rw [integral_finset_sum _ (fun J _=>(z J).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_bound data fac up ep
    (exp_nonneg 4) cent) rn)
  rw [sum_mul]
  apply sum_le_sum;intro J _
  have l:(J.card:ℝ)^2≤(1+(J.card:ℝ))^9:=by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 2).trans ?_
    exact pow_le_pow_right₀ (by simp) (by decide)
  apply (z J).est.trans
  have f:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (w J)) rn
  exact le_trans (le_of_eq (by ring)) f

end OrdinaryWildThreeHalves.EvenFit.One
