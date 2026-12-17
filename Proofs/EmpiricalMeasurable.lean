import EmpiricalRankEvents
open MeasureTheory Set
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalRankEvents
open Experiments EmpiricalCalibration FiniteEmpiricalQuantile

variable {n p:ℕ} [NeZero n] [NeZero p]

theorem maximum_measurable (s:Target):Measurable (@maximum n p _ s):=by
  apply measurable_of_Iic
  intro t
  have eq:(@maximum n p _ s) ⁻¹' Iic t = ⋂j:Fin p,{x:Rows n p|coordScore s (component x j)≤t}:=by
    ext x;change maximum s x≤t ↔ _;simp only [maximum_le_iff,Set.mem_iInter,Set.mem_setOf_eq]
  rw [eq];apply MeasurableSet.iInter
  intro j;apply measurableSet_le _ measurable_const
  cases s with
  | upper => exact component_measurable j
  | absolute => exact (component_measurable j).abs

theorem selected_measurable (pick:Labels n) :
    Measurable (fun x:Rows n p=>selected x pick):=by
  unfold selected centered
  fun_prop

theorem finite_mass_measurable {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι] (E:Ω→ι→Prop)
    (he:∀i,MeasurableSet {ω | E ω i}):Measurable (fun ω=>mass (E ω)):=by
  classical
  unfold mass freq
  apply Measurable.div _ measurable_const
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (he i) measurable_const measurable_const

private theorem strict_obs {s:Target}:Measurable (leftRank (n:=n) (p:=p) s):=by
  apply finite_mass_measurable (fun x i=>maximum s (selected x i)<maximum s x)
  exact fun i=>measurableSet_lt ((maximum_measurable s).comp (selected_measurable i)) (maximum_measurable s)

theorem inclusive_obs:Measurable (empiricalRank (n:=n) (p:=p)):=by
  apply finite_mass_measurable (fun x i=>maximum .absolute (selected x i)≤maximum .absolute x)
  exact fun i=>measurableSet_le ((maximum_measurable .absolute).comp (selected_measurable i)) (maximum_measurable .absolute)

theorem nestedStrict_measurable:Measurable (nestedStrictRank (n:=n) (p:=p)):=by
  apply finite_mass_measurable (fun x i=>empiricalRank (selected x i)<empiricalRank x)
  exact fun i=>measurableSet_lt (inclusive_obs.comp (selected_measurable i)) inclusive_obs

theorem nestedInclusive_measurable (s:Target):Measurable (nestedInclusiveRank (n:=n) (p:=p) s):=by
  apply finite_mass_measurable (fun x i=>leftRank s (selected x i)≤leftRank s x)
  exact fun i=>measurableSet_le (strict_obs.comp (selected_measurable i)) strict_obs

theorem ordinary_measurable (s:Target){a:ℝ}(lo:0<a)(hi:a≤1):
    MeasurableSet {x:Rows n p|empiricalSingle s x a}:=by
  have eq : {x:Rows n p|empiricalSingle s x a}={x|leftRank s x<a}:=Set.ext (fun x=>empirical_direct_order s x lo hi)
  rw [eq];exact measurableSet_lt strict_obs measurable_const

theorem prepivot_measurable {a:ℝ}(lo:0<a)(hi:a≤1):
    MeasurableSet {x:Rows n p|prepivot x a}:=by
  have eq : {x:Rows n p|prepivot x a}={x|nestedStrictRank x<a}:=Set.ext (fun x=>prepivot_exact x lo hi)
  rw [eq];exact measurableSet_lt nestedStrict_measurable measurable_const

theorem double_measurable (s:Target){η a:ℝ}(ep:0<η)(eu:η≤1)(lo:0<a)(hi:a≤1):
    MeasurableSet {x:Rows n p|empiricalDouble s x η a}:=by
  have eq:{x:Rows n p|empiricalDouble s x η a}=
      {x|leftRank s x<1-η/2} ∩ ({x|leftRank s x<η/2} ∪ {x|nestedInclusiveRank s x<a}):=
    Set.ext fun x=>double_exact s x ep eu lo hi
  rw [eq]
  exact (measurableSet_lt strict_obs measurable_const).inter ((measurableSet_lt strict_obs measurable_const).union
    (measurableSet_lt (nestedInclusive_measurable s) measurable_const))

end SelfNormalized.EmpiricalRankEvents
#print axioms SelfNormalized.EmpiricalRankEvents.double_measurable
#print axioms SelfNormalized.EmpiricalRankEvents.ordinary_measurable
#print axioms SelfNormalized.EmpiricalRankEvents.prepivot_measurable
