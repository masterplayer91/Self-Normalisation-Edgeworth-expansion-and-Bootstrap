import SelfNormalized.Section818Unconditional
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (Parameters Data curve)
open SelfNormalized.Experiments (maximum)
variable {k l n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c s:ℝ}
set_option maxHeartbeats 1600000

/-- Gaussian intersection weights of the subsets containing a discarded coordinate. -/
def maskBill (A:Matrix (Fin p) (Fin p) ℝ) (s z c:ℝ) (x:Rows n p) :=
  ∑ J:Finset (Fin p),weight A s z J * (if J⊆keepColumns c x then (0:ℝ) else 1)

def unionBill (A:Matrix (Fin p) (Fin p) ℝ) (s z:ℝ)
    (E:Fin p→Set (Rows n p)) (x:Rows n p):=
  ∑J:Finset (Fin p),weight A s z J*((⋃j∈J,E j).indicator (fun _=>(1:ℝ)) x)

theorem mask_as_union (A:Matrix (Fin p) (Fin p) ℝ) (s z c:ℝ):
    maskBill (n:=n) A s z c=unionBill A s z (omittedColumn c):=by
  classical
  funext x
  unfold maskBill unionBill
  refine sum_congr rfl ?_
  intro J _
  have eq:x∉⋃j∈J,omittedColumn c j ↔ J⊆keepColumns c x:=by
    simp only [Set.mem_iUnion,not_exists,Finset.subset_iff,mem_keep]
  split
  next h =>rw [Set.indicator_of_not_mem (eq.mpr h)]
  next h =>rw [Set.indicator_of_mem (not_not.mp (mt eq.mp h))]

theorem union_charge [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {A:Matrix (Fin p) (Fin p) ℝ} (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (μ:Measure (Rows n p)) [IsProbabilityMeasure μ]
    (E:Fin p→Set (Rows n p)) (mE:∀j,MeasurableSet (E j))
    {r:ℝ} (rn:0≤r) (cost:∀j,μ.real (E j)≤r):
    Charge μ (unionBill A s z E) (sumBudget U η z*r):=by
  let F:=fun (J:Finset (Fin p))=> (⋃j∈J,E j).indicator (fun _=>(1:ℝ))
  have b(J:Finset (Fin p)): Charge μ (F J) ((1+(J.card:ℝ))^9*r):=by
    have m:MeasurableSet (⋃j∈J,E j):=MeasurableSet.iUnion (fun j=>
      MeasurableSet.iUnion (fun _=> mE j))
    refine ⟨measurable_const.indicator m, fun _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _,
      (integrable_const _).indicator m,?_⟩
    unfold F
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
    apply (measureReal_biUnion_finset_le J E).trans
    apply (sum_le_sum fun j _=>cost j).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by simp) (by decide))) rn
  have h(J:Finset (Fin p)):=(b J).mul (weight_nn zn A s J)
  let H:=fun J x=>weight A s z J*F J x
  change Charge μ (fun x=>∑J,H J x) _
  refine ⟨Finset.measurable_sum _ (fun j _=>(h j).meas),fun x=>sum_nonneg
    (fun j _=>(h j).nn x),integrable_finset_sum _ (fun j _=>(h j).int),?_⟩
  rw [integral_finset_sum _ (f:=H) (fun j _=>(h j).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_bound data fac up ep zn central) rn)
  rw [sum_mul]
  exact sum_le_sum fun j _=>(h j).est.trans_eq (by rw [mul_assoc])

theorem mask_charge (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (cp:0<c) (cu:c≤1/8):
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    Charge (sample P n) (maskBill A s z c) (L * rate n p^2) := by
  have mn:=h.moment
  have nn:0≤deletionConstant M c:=by unfold deletionConstant;positivity
  have sp:0<sumBudget U η z:=exp_pos _
  refine ⟨sumBudget U η z*(1+deletionConstant M c),by positivity,?_⟩
  intro n p _ _ P A data fac s central
  rw [mask_as_union,mul_assoc]
  have m:fourthClass P M:=fun j=>((Move.design data).1 j).2.2
  refine union_charge (Move.design data) fac (h.lower.trans_le h.ordered) h.eta_pos zn central
    _ _ (omittedColumn_measurable c) (by positivity) ?_
  intro j
  by_cases ru:rate n p≤1
  · have w:=omitted_column_rate P j cp (cu.trans (by norm_num)) ru (m j).1 (m j).2
    exact w.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right nn)
      (one_le_pow₀ (le_of_not_ge ru)))

end OrdinaryWildThreeHalves.EvenFit
