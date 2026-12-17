import CurveEvents
open MeasureTheory Set Real
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.PhysicalTail
open ScalarMarked FaceDeletion EndpointVariance PopulationAssembly Specification Experiments

def accept (weak keep:Bool) (t x:ℝ):Prop:=if keep then exceed weak t x else ¬exceed weak t x

theorem curve_meas {Ω:Type*} [MeasurableSpace Ω] {n:ℕ} {u:Ω→ℝ} (um:Measurable u) {c:ℝ→ℝ} (cm:Measurable c):
    Measurable (curve (n:=n) u c) := by unfold curve rowsum;fun_prop

private theorem curve_event_meas {Ω:Type*} [MeasurableSpace Ω] {n:ℕ} {u:Ω→ℝ} (um:Measurable u) {c:ℝ→ℝ} (cm:Measurable c)
    (weak:Bool) (t:ℝ):MeasurableSet {y:Fin n→Ω|exceed weak t (curve u c y)} := by
  cases weak
  · exact measurableSet_lt measurable_const (curve_meas um cm)
  · exact measurableSet_le measurable_const (curve_meas um cm)

/-- The exact signed face experiment in the population rectangle, transferred to an
upper-face comparison on the reflected or unreflected row law. Complements cancel
out of symmetric difference, including atomic endpoints. -/
theorem signed_curve {p n:ℕ} (P:RowLaw p) (j:Fin p) (sg weak keep:Bool) (τ t:ℝ) {c d:ℝ→ℝ} (cm:Measurable c) (dm:Measurable d) :
    let u:=fun y:Vec p=>truncate τ (y j)
    let Q:=if sg then reflected P else P
    (rowArray n P).real ({x|accept weak keep t (signed sg (modifiedStatistic τ c x j))} ∆
      {x|accept weak keep t (signed sg (modifiedStatistic τ d x j))}) =
      (array (Q:Measure (Vec p)) n).real ({x|exceed weak t (curve u c x)}∆{x|exceed weak t (curve u d x)}) := by
  intro u Q
  let A: Set (Fin n→Vec p):={x|exceed weak t (signed sg (modifiedStatistic τ c x j))}
  let B: Set (Fin n→Vec p):={x|exceed weak t (signed sg (modifiedStatistic τ d x j))}
  have simpOne (x:Rows n p) (f:ℝ→ℝ):
      accept weak keep t (signed sg (modifiedStatistic τ f x j)) ↔
      (if keep then exceed weak t (signed sg (modifiedStatistic τ f x j)) else ¬exceed weak t (signed sg (modifiedStatistic τ f x j))) := Iff.rfl
  have signuse : ({x:Rows n p|accept weak keep t (signed sg (modifiedStatistic τ c x j))} ∆
      {x|accept weak keep t (signed sg (modifiedStatistic τ d x j))})=A∆B := by
    ext x
    cases keep <;> simp only [A,B,accept,Set.mem_symmDiff,Set.mem_setOf_eq,Bool.false_eq_true,if_false,if_true] <;> tauto
  rw [signuse]
  cases sgn:sg
  · have e:Q=P:=by dsimp only [Q];rw [sgn];rfl
    rw [e];congr 1;ext x
    simp [A,B,sgn,signed,curve_coordinate,u]
  have neg:Q=reflected P:=by dsimp only [Q];rw [sgn];rfl
  rw [neg]
  have nm:Measurable (fun x:Vec p=> -x):=measurable_neg
  have pr:=measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) (fun _:Fin n=>(reflected P:Measure (Vec p)))
    (fun _=>nm.measurePreserving (P:Measure (Vec p)))
  have um:Measurable u:=by unfold u truncate;exact (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply j).abs measurable_const) measurable_const
  have tr:=pr.measureReal_preimage (((curve_event_meas (n:=n) um cm weak t).symmDiff (curve_event_meas um dm weak t)).nullMeasurableSet)
  unfold array rowArray; rw [←tr];congr 1;ext x
  have odd (z:Vec p):u (-z)= -u z:=by unfold u truncate;simp;split_ifs <;> simp
  have rev (f:ℝ→ℝ):curve u f (fun i=> -(x i))= -(curve u f x) := by simp [curve,rowsum,odd,mul_neg,neg_div]
  change (x∈A∆B) ↔ (fun i=> -(x i)) ∈ {x|exceed weak t (curve u c x)}∆{x|exceed weak t (curve u d x)}
  simp only [A,B,Set.mem_symmDiff,Set.mem_setOf_eq,sgn,signed,if_true,curve_coordinate,rev]
  rfl
end SelfNormalized.PhysicalTail
end
