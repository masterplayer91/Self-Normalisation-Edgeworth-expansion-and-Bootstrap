import IidMarkedDecisions
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalContamination
open Experiments Specification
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

open SelfNormalized.EmpiricalRankEvents in
theorem bootstrap_coverage_one_mark [NeZero n] [NeZero p](β:Measure Bool)[IsProbabilityMeasure β](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z)(j:Method){η a:ℝ}
    (ep:0<η)(eh:η≤1/2)(ha:a∈Icc η (1-η)):
    let P:=mixtureRows β μ Y Z my mz;let F:=fixedMass μ Y Z {x:Rows n p|rule j η x a};let u:=β.real {true}
    |coverage P (rule (n:=n) j η) a-F ∅-u*∑i,(F {i}-F ∅)|≤n*((n:ℝ)-1)*u^2:=by
  let A:Set (Rows n p):={x|rule j η x a}
  have me:MeasurableSet A:=by
    have eq:A={x|pivot j η x<a}:=Set.ext (fun x=>rule_iff j x ep (by linarith) (ep.trans_le ha.1) (by linarith [ha.2]))
    rw [eq];exact measurableSet_lt (pivot_measurable j η) measurable_const
  exact row_event_one_mark β μ Y Z my mz A me
end SelfNormalized.EmpiricalContamination
#print axioms SelfNormalized.EmpiricalContamination.bootstrap_coverage_one_mark
