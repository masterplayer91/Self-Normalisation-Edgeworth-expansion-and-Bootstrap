import SelfNormalized.Section821OneEnvelope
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

theorem basic_mark4 [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    (an:0≤M) (cp:0<c) (cu:c≤1/2) (ru:rate n p≤1)
    (fi:Integrable (fun y=>y j^4) (P:Measure (Vec p)))
    (six:(∫y,y j^4 ∂(P:Measure (Vec p)))≤M) (L:ℝ):
    (sample P n).real {x|amplify L x∈omittedColumn c j} ≤ deletionConstant (L^4*M) c*(rate n p)^2:=by
  let Z:Vec p→ℝ:=fun _=>0
  have xi:Integrable (fun y=>(L*y j)^4) (P:Measure (Vec p)):=by
    simp_rw [mul_pow];exact fi.const_mul _
  have m:(∫y,(L*y j)^4 ∂(P:Measure (Vec p)))≤L^4*M:=by
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left six (by positivity)
  have e:=random_center_deletion (n:=n) (p:=p) P (fun y=>L*y j) Z Z
    (by fun_prop) measurable_const measurable_const (fun _=>0) measurable_const 0 cp cu ru xi m
  have u:affineLeaveTwoTail P n Z Z 0≤1:=by
    unfold affineLeaveTwoTail
    apply Finset.sup'_le;intro I _
    split_ifs
    · letI:IsProbabilityMeasure (Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure (Vec p))):=
        Measure.pi.instIsProbabilityMeasure _
      exact measureReal_le_one
    · exact zero_le_one
  have r:=e.trans (mul_le_mul_of_nonneg_left u (show 0≤deletionConstant (L^4*M) c*(rate n p)^2 by unfold deletionConstant;positivity))
  rw [mul_one] at r
  refine le_trans (measureReal_mono ?_) r
  intro x h
  exact ⟨h,sq_nonneg _⟩

theorem amplified_price4 [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (an:0≤M) (up:0<U) (ep:0<η) (cp:0<c) (cu:c≤1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (ru:rate n p≤1) (T:ℝ):
    Charge (sample P n) (fun x=>maskBill A s (exp 7) c (amplify T x))
      (sumBudget U η (exp 7)*deletionConstant (T^4*M) c*rate n p^2):=by
  let E(j:Fin p):Set (Rows n p):={x|amplify T x∈omittedColumn c j}
  have em(j):MeasurableSet (E j):=(omittedColumn_measurable c j).preimage
    (show Measurable (@amplify n p T) by unfold amplify;fun_prop)
  have cost(j): (sample P n).real (E j)≤deletionConstant (T^4*M) c*rate n p^2:=by
    exact basic_mark4 P j an cp cu ru (data.1 j).2.2.1 (data.1 j).2.2.2 T
  rw [mul_assoc]
  have eq: (fun x:Rows n p=>maskBill A s (exp 7) c (amplify T x))=unionBill A s (exp 7) E:=by
    funext x
    rw [mask_as_union]
    apply sum_congr rfl;intro J _
    have e:x∈⋃j∈J,E j ↔ amplify T x∈⋃j∈J,omittedColumn c j:=by simp [E]
    by_cases h:x∈⋃j∈J,E j
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (e.mp h)]
    · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt e.mpr h)]
  rw [eq]
  exact union_charge data fac up ep (exp_nonneg _) cent _ _ em (by unfold deletionConstant;positivity) cost


end OrdinaryWildThreeHalves.EvenFit.One
