import SelfNormalized.Section820SpikeTilt
import SelfNormalized.Section820SpikeMGF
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

/-- Weighted probability that an amplified original coordinate is marked.
The row tilt is bounded and keeps the sixth moment finite. -/
theorem spike_charge {M₆ L c C:ℝ} (an:0≤M₆) (cp:0<c) (cu:c≤1/2) (cn:0≤C) :
    ∃K:ℝ,0<K ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p)),
    Section811.dataClass6 P M κ U M₆ → rate n p ≤1 →∀j:Fin p,
    Charge (sample P n) ({x|amplify L x∈omittedColumn c j}.indicator
      (fun x=>exp (C*spikePrice x j))) (K*(logSize n p^3/n)^2/logSize n p^2):=by
  let A:=exp (2*C)*M₆
  let T:=L^6*A
  let R:=exp (C*exp C*(1+M₆))
  have ap:0≤A:=by unfold A;positivity
  have tp:0≤T:=by unfold T;positivity
  have sn:0≤sixthConst T c:=by unfold sixthConst;positivity
  have rp:0<R:=exp_pos _
  refine ⟨R*sixthConst T c+1,by positivity,?_⟩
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
  obtain ⟨fi,six⟩:=data.2 j
  have ei:Integrable (fun x=>exp (g x)) μ:=by
    apply (integrable_const (exp C)).mono' gm.exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (cap x))
  have fi':Integrable (fun y=>y j^6) (Q:Measure (Vec p)):=by
    apply (integrable_tilted_iff ei _).mpr
    simp only [smul_eq_mul]
    apply (fi.const_mul (exp C)).mono' (ei.aestronglyMeasurable.mul fi.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (by positivity:0≤exp (g x)*x j^6)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans (cap x))) (by positivity)
  have mq:(∫y,y j^6 ∂(Q:Measure (Vec p)))≤A:=
    (tilted_expectation_bound P gm cap fi (fun _=>by positivity)).trans
      (mul_le_mul_of_nonneg_left six (exp_nonneg _))
  have v:=spike_mark Q j ap cp cu ru fi' mq L
  obtain ⟨ig,eq⟩:=spike_change P g gm cap n em
  let f:=fun x:Rows n p=>exp (∑i,g (x i))
  have fg:(fun x:Rows n p=>exp (C*spikePrice x j))=f:=by
    funext x; simp only [spikePrice,mul_sum,f,g]
  rw [fg]
  have fm:Measurable f:=by unfold f;fun_prop
  refine ⟨fm.indicator em,fun x=>indicator_nonneg (fun _ _=>exp_nonneg _) _,ig.indicator em,?_⟩
  rw [integral_indicator em,eq]
  have y:=mul_le_mul (spike_mgf j an cn ru fi six) v measureReal_nonneg rp.le
  refine y.trans ?_
  rw [le_div_iff₀ (by have:=logSize_ge_one n p;positivity : 0<logSize n p^2),mul_assoc]
  have z:=sixth_price tp cp ru
  rw [rate_squared] at z
  exact (mul_le_mul_of_nonneg_left z rp.le).trans (by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit.One
