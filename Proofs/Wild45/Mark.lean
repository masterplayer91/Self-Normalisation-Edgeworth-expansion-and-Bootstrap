import Wild45.Base


/-! The one-mark comparison from Proposition 3.6, adapted to the row law
and exact decision events of Section 4. The fixed pattern may be arbitrary. -/
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
namespace Wild45

/-- First-order change of any finite decision table, evaluated at the actual
set of contaminated rows. The bound counts ordered pairs of distinct marks. -/
theorem decision_linearization {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset I→ℝ)(unit:∀s,0≤F s ∧ F s≤1)(s:Finset I):
    |F s-F ∅-∑i∈s,(F {i}-F ∅)|≤(s.card:ℝ)*(s.card-1) :=by
  by_cases sm:s.card≤1
  · rcases Finset.card_le_one.mp sm with q
    by_cases em:s=∅
    · simp [em]
    · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr em
      have one:s={i}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj=>q j hj i hi⟩
      simp [one]
  · have two:(2:ℝ)≤s.card:=by exact_mod_cast (show 2≤s.card by omega)
    have u:=(unit s);have o:=unit ∅
    have l: (0:ℝ)≤∑i∈s,F {i}:=sum_nonneg (fun i _=>(unit _).1)
    have v:(∑i∈s,F {i})≤s.card:=by simpa using (sum_le_sum (s:=s) (fun i _=>(unit {i}).2))
    rw [Finset.sum_sub_distrib];simp only [Finset.sum_const,nsmul_eq_mul]
    apply abs_le.2
    constructor
    · nlinarith only [u.1,o.1,v,mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤s.card by linarith)) o.1,
          mul_nonneg (show (0:ℝ)≤s.card by positivity) (sub_nonneg.mpr two)]
    · nlinarith only [u.2,l,o.2,mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤s.card by linarith)) (sub_nonneg.mpr o.2),
          mul_nonneg (show (0:ℝ)≤s.card by positivity) (sub_nonneg.mpr two)]

/-- The ordered-pair form exposes the two-coordinate probabilities in the
second-order error and avoids imposing symmetry on the procedure. -/
theorem decision_pair_bound {I:Type*} [Fintype I] [DecidableEq I]
    (F:Finset I→ℝ)(unit:∀s,0≤F s ∧ F s≤1)(s:Finset I):
    |F s-F ∅-∑i∈s,(F {i}-F ∅)|≤
      ∑i:I,∑j∈univ.erase i,if i∈s ∧ j∈s then (1:ℝ) else 0:=by
  apply (decision_linearization F unit s).trans_eq
  have inner (i:I):(∑j∈univ.erase i,if i∈s ∧ j∈s then (1:ℝ) else 0)=
      if i∈s then ((s.card:ℝ)-1) else 0:=by
    by_cases hi:i∈s
    · simp only [hi,true_and,if_true,←Finset.sum_filter]
      have e:(univ.erase i).filter (fun j=>j∈s)=s.erase i:=by ext j;simp [and_comm, and_left_comm]
      rw [e,Finset.sum_const,Finset.card_erase_of_mem hi];simp only [nsmul_eq_mul,mul_one]
      rw [Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩)];norm_num
    · simp [hi]
  rw [sum_congr rfl (fun i _=>inner i),←Finset.sum_filter]
  simp
  ring

open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints (Rows RowLaw)
open scoped ENNReal
section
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
end
variable {Ω:Type*}[MeasurableSpace Ω] {p n:ℕ}

def takeRows (Y Z:Ω→Vec p)(s:Finset (Fin n))(z:Fin n→Ω):Rows n p:=
  fun i=>if i∈s then Z (z i) else Y (z i)

private theorem take_meas (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z)(s:Finset (Fin n)):
    Measurable (takeRows Y Z s):=measurable_pi_lambda _ (fun i=>by by_cases h:i∈s <;>
       simp only [takeRows,h,if_true,if_false] <;> first |exact my.comp (measurable_pi_apply i)|exact mz.comp (measurable_pi_apply i))

def rowChoice (Y Z:Ω→Vec p)(z:Bool×Ω):Vec p:=if z.1=true then Z z.2 else Y z.2

private theorem choice_meas (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z):Measurable (rowChoice Y Z):=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) (mz.comp measurable_snd) (my.comp measurable_snd)

/-- Actual iid contaminated row law, for any coupling of an unmarked and a
marked row independent of its Bernoulli indicator. -/
def mixtureRows (β:Measure Bool)[IsProbabilityMeasure β](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z):RowLaw p :=
  ⟨(β.prod μ).map (rowChoice Y Z),isProbabilityMeasure_map (choice_meas Y Z my mz).aemeasurable⟩

def fixedMass (μ:Measure Ω)(Y Z:Ω→Vec p)(A:Set (Rows n p))(s:Finset (Fin n)):ℝ:=
  (Measure.pi (fun _:Fin n=>μ)).real ((takeRows Y Z s) ⁻¹' A)

/-- The finite bound concerns the literal probability of every measurable row
event. In particular its first-order coefficient uses the actual bootstrap
decisions with one changed row, without an exchangeability requirement on A. -/
theorem row_event_one_mark (β:Measure Bool)[IsProbabilityMeasure β](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z)(A:Set (Rows n p))(ma:MeasurableSet A):
    let P:=mixtureRows β μ Y Z my mz; let F:=fixedMass μ Y Z A;let u:=β.real {true}
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real A-F ∅-u*∑i,(F {i}-F ∅)|≤n*((n:ℝ)-1)*u^2 :=by
  intro P F u
  let B:=Measure.pi (fun _:Fin n=>β);let D:=Measure.pi (fun _:Fin n=>μ)
  let sel:=fun z:(Fin n→Bool)×(Fin n→Ω)=>takeRows Y Z (hits z.1) z.2
  have pr:MeasurePreserving sel (B.prod D) (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=by
    have pr0:MeasurePreserving (rowChoice Y Z) (β.prod μ) (P:Measure (Vec p)):=⟨choice_meas Y Z my mz,rfl⟩
    have all:=(measurePreserving_pi (fun _:Fin n=>β.prod μ) (fun _=>(P:Measure (Vec p))) (fun _=>pr0)).comp
      (measurePreserving_arrowProdEquivProdArrow Bool Ω (Fin n) (fun _=>β) (fun _=>μ)).symm
    convert all using 1
    ext z i j
    dsimp only [sel,takeRows,rowChoice]
    simp [hits];rfl
  have ev (b:Fin n→Bool):(Prod.mk b ⁻¹' (sel ⁻¹' A))=takeRows Y Z (hits b) ⁻¹' A:=rfl
  have eq:(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real A=∫b,F (hits b) ∂B:=by
    rw [←pr.measureReal_preimage ma.nullMeasurableSet,measureReal_def,Measure.prod_apply (pr.measurable ma),
       ←integral_toReal (measurable_measure_prodMk_left (pr.measurable ma)).aemeasurable (ae_of_all _ fun _=>measure_lt_top _ _)]
    rfl
  rw [eq]
  simpa only [Fintype.card_fin] using iid_marked_decision β F
    (fun s=>⟨measureReal_nonneg,measureReal_le_one⟩)


end Wild45
#print axioms Wild45.row_event_one_mark
