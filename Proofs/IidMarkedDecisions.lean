import OneMarkDecision
open MeasureTheory Finset Set Real
open scoped BigOperators Classical ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalContamination
variable {I:Type*} [Fintype I] [DecidableEq I]
def hits (b:I→Bool):Finset I:=Finset.univ.filter (fun i=>b i=true)

/-- Exact cylinder probability for the rowwise iid contamination indicators. -/
theorem mark_cylinder (β:Measure Bool)[IsProbabilityMeasure β] (s:Finset I):
    (∫b:I→Bool, if s⊆hits b then (1:ℝ) else 0 ∂Measure.pi (fun _=>β))=(β.real {true})^s.card :=by
  let E:Set (I→Bool):={b|s⊆hits b}
  let T:=fun i:I=>if i∈s then ({true}:Set Bool) else Set.univ
  have eq:E=Set.univ.pi T:=by
    ext b
    change s⊆hits b ↔ b∈Set.univ.pi T
    simp only [mem_univ_pi]
    constructor
    · intro h i;by_cases hi:i∈s
      · simpa [T,hi] using (show b i=true from (mem_filter.mp (h hi)).2)
      · simp [T,hi]
    · intro h i hi;apply mem_filter.mpr ⟨mem_univ _,?_⟩;simpa [T,hi] using h i
  have funid: (fun b:I→Bool=>if s⊆hits b then (1:ℝ) else 0)=E.indicator (fun _=>1):=by ext b;by_cases h:s⊆hits b <;> simp [Set.indicator,E,h]
  rw [funid,integral_indicator (Set.toFinite E).measurableSet,setIntegral_const,smul_eq_mul,mul_one,eq,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have each (i:I):(β (T i)).toReal=if i∈s then β.real {true} else 1:=by
    by_cases hi:i∈s
    · simp only [T,hi,if_true,measureReal_def]
    · simp only [T,hi,if_false,measure_univ,ENNReal.toReal_one]
  rw [prod_congr rfl (fun i _=>each i)]
  simp [Finset.prod_ite,Measure.real]

/-- Finite-sample expansion of the actual iid Bernoulli mask experiment
for every bounded decision table, with a uniform two-or-more-mark remainder. -/
theorem iid_marked_decision (β:Measure Bool)[IsProbabilityMeasure β](F:Finset I→ℝ)
    (unit:∀s,0≤F s ∧ F s≤1):
    let u:=β.real {true};let n:ℝ:=Fintype.card I
    |(∫b:I→Bool,F (hits b) ∂Measure.pi (fun _=>β))-F ∅-u*∑i,(F {i}-F ∅)|≤n*(n-1)*u^2 :=by
  intro u n
  let μ:=Measure.pi (fun _:I=>β)
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let g (i:I) (b:I→Bool):ℝ:=if i∈hits b then 1 else 0
  let w (i j:I)(b:I→Bool):ℝ:=if i∈hits b ∧ j∈hits b then 1 else 0
  have one(i:I):(∫b,g i b ∂μ)=u:=by simpa [g] using mark_cylinder β ({i}:Finset I)
  have two(i j:I)(h:j≠i):(∫b,w i j b ∂μ)=u^2:=by simpa [w,Finset.insert_subset_iff,h.symm] using mark_cylinder β ({i,j}:Finset I)
  let lin:=fun b:I→Bool=>∑i,g i b*(F {i}-F ∅)
  let pairs:=fun b:I→Bool=>∑i,∑j∈univ.erase i,w i j b
  have il:(∫b,lin b ∂μ)=u*∑i,(F {i}-F ∅):=by
    dsimp only [lin];rw [integral_finset_sum _ (fun i _=>Integrable.of_finite),Finset.mul_sum]
    apply sum_congr rfl;intro i _;rw [integral_mul_const,one]
  have ip:(∫b,pairs b ∂μ)=n*(n-1)*u^2:=by
    dsimp only [pairs];rw [integral_finset_sum _ (fun i _=>Integrable.of_finite)]
    by_cases em:IsEmpty I
    · letI:=em;simp [n]
    · haveI:Nonempty I:=not_isEmpty_iff.mp em
      have nn:1≤Fintype.card I:=Fintype.card_pos
      calc (∑i,∫b,∑j∈univ.erase i,w i j b ∂μ)=∑i:I,∑j∈univ.erase i,u^2:=by
            apply sum_congr rfl;intro i _
            rw [integral_finset_sum _ (fun j _=>Integrable.of_finite)]
            exact sum_congr rfl (fun j hj=>two i j (ne_of_mem_erase hj))
           _ = n*(n-1)*u^2:=by simp [n,Nat.cast_sub nn];ring
  have ineq(b:I→Bool):|F (hits b)-F ∅-lin b|≤pairs b:=by
    have sumid:lin b=∑i∈hits b,(F {i}-F ∅):=by
      dsimp only [lin,g];simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter];simp
    rw [sumid];exact decision_pair_bound F unit (hits b)
  rw [←il,←ip,←show (∫_:I→Bool,F ∅ ∂μ)=F ∅ by simp,
      ←integral_sub (Integrable.of_finite) (Integrable.of_finite),
      ←integral_sub (Integrable.of_finite) (Integrable.of_finite)]
  apply (abs_integral_le_integral_abs).trans
  exact integral_mono Integrable.of_finite Integrable.of_finite ineq
end SelfNormalized.EmpiricalContamination
#print axioms SelfNormalized.EmpiricalContamination.iid_marked_decision
