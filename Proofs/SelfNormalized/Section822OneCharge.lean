import SelfNormalized.Section822OneOmit
import SelfNormalized.Section822OneMGF
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge


theorem spike_mark4 [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    (cp:0<c) (cu:c≤1/2) (L:ℝ) (small:rate n p≤deletionRadius4 (L^4*M) c)
    (fi:Integrable (fun y=>y j^4) (P:Measure (Vec p)))
    (m4:(∫y,y j^4 ∂(P:Measure (Vec p)))≤M):
    (sample P n).real {x|amplify L x∈omittedColumn c j} ≤ deletionPrice4 (L^4*M) c*(logSize n p^2/n):=by
  have xi:Integrable (fun y=>(L*y j)^4) (P:Measure (Vec p)):=by
    simp_rw [mul_pow];exact fi.const_mul _
  have m:(∫y,(L*y j)^4 ∂(P:Measure (Vec p)))≤L^4*M:=by
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left m4 (by positivity)
  exact omitted_sharp4 P (fun y=>L*y j) (by fun_prop) cp cu small xi m

/-- Weighted probability that an amplified original coordinate is marked.
The row tilt is bounded and keeps the fourth moment finite. -/
theorem spike_charge4 { L c C:ℝ} (an:0≤M) (cp:0<c) (cu:c≤1/2) (cn:0≤C) :
    ∃K:ℝ,0<K ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → rate n p ≤deletionRadius4 (L^4*(exp (2*C)*M)) c →∀j:Fin p,
    Charge (sample P n) ({x|amplify L x∈omittedColumn c j}.indicator
      (fun x=>exp (C*spikePrice x j))) (K*(logSize n p^2/n)):=by
  let A:=exp (2*C)*M
  let T:=L^4*A
  let R:=exp (C*exp C*(1+M))
  have ap:0≤A:=by unfold A;positivity
  have tp:0≤T:=by unfold T;positivity
  have sn:0<deletionPrice4 T c:=deletionPrice4_pos tp cp
  have rp:0<R:=exp_pos _
  refine ⟨R*deletionPrice4 T c,by positivity,?_⟩
  intro n p _ _ P data ru j
  let g:=fun x:Vec p=>C * min 1 ((√(logSize n p)/√(n:ℝ)*|x j|)^3)
  have gm:Measurable g:=by dsimp only [g];fun_prop
  have cap(x):|g x|≤C:=by
    rw [abs_of_nonneg (by dsimp [g];positivity : 0≤g x)]
    exact mul_le_of_le_one_right cn (min_le_left ..)
  let Q:=rowTilt P g gm cap
  let μ:Measure (Vec p):=P
  let E:={x:Rows n p|amplify L x∈omittedColumn c j}
  have em:MeasurableSet E:=(omittedColumn_measurable c j).preimage
    (show Measurable (@amplify n p L) by unfold amplify;fun_prop)
  obtain ⟨fi,six⟩:=(data.1 j).2.2
  have ei:Integrable (fun x=>exp (g x)) μ:=by
    apply (integrable_const (exp C)).mono' gm.exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (cap x))
  have fi':Integrable (fun y=>y j^4) (Q:Measure (Vec p)):=by
    apply (integrable_tilted_iff ei _).mpr
    simp only [smul_eq_mul]
    apply (fi.const_mul (exp C)).mono' (ei.aestronglyMeasurable.mul fi.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (by positivity:0≤exp (g x)*x j^4)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans (cap x))) (by positivity)
  have mq:(∫y,y j^4 ∂(Q:Measure (Vec p)))≤A:=
    (tilted_expectation_bound P gm cap fi (fun _=>by positivity)).trans
      (mul_le_mul_of_nonneg_left six (exp_nonneg _))
  have v:=spike_mark4 Q j cp cu L ru fi' mq
  obtain ⟨ig,eq⟩:=spike_change P g gm cap n em
  let f:=fun x:Rows n p=>exp (∑i,g (x i))
  have fg:(fun x:Rows n p=>exp (C*spikePrice x j))=f:=by
    funext x; simp only [spikePrice,mul_sum,f,g]
  rw [fg]
  have fm:Measurable f:=by unfold f;fun_prop
  refine ⟨fm.indicator em,fun x=>indicator_nonneg (fun _ _=>exp_nonneg _) _,ig.indicator em,?_⟩
  rw [integral_indicator em,eq]
  have y:=mul_le_mul (spike_mgf4 j an cn (ru.trans (min_le_left ..)) fi six) v measureReal_nonneg rp.le
  refine y.trans ?_
  exact (mul_assoc R (deletionPrice4 T c) _).symm.le

end OrdinaryWildThreeHalves.EvenFit.One
