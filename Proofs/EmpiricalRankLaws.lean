import EmpiricalMeasurable
open MeasureTheory Set
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalRankEvents
open Experiments EmpiricalCalibration Specification

def protectedRank (s:Target)(η:ℝ){n p:ℕ}[NeZero n][NeZero p](x:Rows n p):ℝ:=
  if leftRank s x < η/2 then 0 else
  if 1-η/2 ≤ leftRank s x then 1 else nestedInclusiveRank s x

theorem double_rank_iff {n p:ℕ}[NeZero n][NeZero p](s:Target)(x:Rows n p){a η:ℝ}
    (ep:0<η)(eu:η≤1)(ap:0<a)(au:a≤1):
    empiricalDouble s x η a ↔ protectedRank s η x < a:=by
  rw [double_exact s x ep eu ap au]
  unfold protectedRank
  split_ifs with lo hi
  · exact ⟨fun _=>ap,fun _=>⟨by linarith,Or.inl lo⟩⟩
  · simp [not_lt.mpr hi,not_lt.mpr au]
  · simp [lo,lt_of_not_ge hi]

inductive Method
| directUpper | calibratedUpper | directAbsolute | prepivotAbsolute
deriving DecidableEq

def rule {n p:ℕ}[NeZero n][NeZero p] (j:Method)(η:ℝ)(x:Rows n p)(a:ℝ):Prop:=
  match j with
  | .directUpper => empiricalSingle .upper x a
  | .calibratedUpper => empiricalDouble .upper x η a
  | .directAbsolute => empiricalSingle .absolute x a
  | .prepivotAbsolute => prepivot x a

def pivot {n p:ℕ}[NeZero n][NeZero p](j:Method)(η:ℝ)(x:Rows n p):ℝ:=
  match j with
  | .directUpper => leftRank .upper x
  | .calibratedUpper => protectedRank .upper η x
  | .directAbsolute => leftRank .absolute x
  | .prepivotAbsolute => nestedStrictRank x

theorem rule_iff {n p:ℕ}[NeZero n][NeZero p](j:Method)(x:Rows n p){a η:ℝ}
    (ep:0<η)(eu:η≤1)(ap:0<a)(au:a≤1):
    rule j η x a ↔ pivot j η x < a:=by
  cases j with
  | directUpper =>exact empirical_direct_order _ x ap au
  | directAbsolute =>exact empirical_direct_order _ x ap au
  | calibratedUpper =>exact double_rank_iff _ x ep eu ap au
  | prepivotAbsolute=>exact prepivot_exact x ap au

theorem pivot_measurable {n p:ℕ}[NeZero n][NeZero p](j:Method)(η:ℝ):
    Measurable (pivot (n:=n) (p:=p) j η):=by
  have ms(s:Target):Measurable (leftRank (n:=n) (p:=p) s):=by
    apply finite_mass_measurable (fun x i=>maximum s (selected x i)<maximum s x)
    exact fun i=>measurableSet_lt ((maximum_measurable s).comp (selected_measurable i)) (maximum_measurable s)
  cases j with
  | directUpper=>exact ms _
  | directAbsolute=>exact ms _
  | prepivotAbsolute=>exact nestedStrict_measurable
  | calibratedUpper=>
    exact Measurable.ite (measurableSet_lt (ms .upper) measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const (ms .upper)) measurable_const (nestedInclusive_measurable .upper))

def pivotLaw {p:ℕ}[NeZero p](j:Method)(η:ℝ)(n:ℕ)[NeZero n](P:RowLaw p):Measure ℝ:=
  (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).map (pivot j η)

instance pivotLaw_probability {p:ℕ}[NeZero p](j:Method)(η:ℝ)(n:ℕ)[NeZero n](P:RowLaw p):
    IsProbabilityMeasure (pivotLaw j η n P):=by
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI : IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))) := Measure.pi.instIsProbabilityMeasure _
  exact isProbabilityMeasure_map (pivot_measurable j η).aemeasurable

theorem coverage_eq {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p)(j:Method){a η:ℝ}
    (ep:0<η)(eu:η≤1)(ap:0<a)(au:a≤1):
    coverage P (rule (n:=n) j η) a = (pivotLaw j η n P).real (Iio a):=by
  unfold coverage pivotLaw
  rw [map_measureReal_apply (pivot_measurable j η) measurableSet_Iio]
  exact congrArg (fun E=>((Measure.pi fun _:Fin n=>(P:Measure (Vec p))) E).toReal) (Set.ext (fun x=>rule_iff j x ep eu ap au))

def pivotError {p:ℕ}[NeZero p](j:Method)(η:ℝ)(n:ℕ)[NeZero n](P:RowLaw p):ℝ:=
  sSup ((fun a=> |(pivotLaw j η n P).real (Iio a)-a|) '' Icc η (1-η))

theorem uniform_error_eq {n p:ℕ}[NeZero n][NeZero p](j:Method)(P:RowLaw p){η:ℝ}(ep:0<η)(eu:η≤1):
    uniformError P (rule (n:=n) j η) η = pivotError j η n P:=by
  unfold uniformError pivotError
  apply congrArg sSup
  apply Set.image_congr
  intro a ha
  rw [coverage_eq P j ep eu (ep.trans_le ha.1) (by linarith [ha.2])]

/-- These parameters are the four unproved analytic targets from the manuscript.
The measured law below always comes from the original iid experiment. -/
def pivotRate (j:Method)(p:ℕ)[NeZero p](q order η M κ K b ρ:ℝ)(d:ℕ):Prop:=
  ∃C:ℝ, 0<C ∧ ∀(n:ℕ)[NeZero n], ∀P:RowLaw p, standardRows P → momentBound P q M →
    spectralBounds P κ K → liftGap P d b ρ → pivotError j η n P ≤ C/(n:ℝ)^order

theorem rate_iff {p:ℕ}[NeZero p](j:Method){η:ℝ}(ep:0<η)(eu:η≤1)(q order M κ K b ρ:ℝ)(d:ℕ):
    FixedEmpiricalRate p (fun _ _=>rule j η) q order η M κ K b ρ d ↔ pivotRate j p q order η M κ K b ρ d:=by
  unfold FixedEmpiricalRate pivotRate
  simp_rw [uniform_error_eq j _ ep eu]

theorem four_rates_iff (p:ℕ)[NeZero p]{η:ℝ}(ep:0<η)(eu:η≤1)(M κ K b ρ:ℝ):
    EmpiricalRates p η M κ K b ρ ↔
      pivotRate .directUpper p 3 (1/2) η M κ K b ρ 2 ∧
      pivotRate .calibratedUpper p 4 1 η M κ K b ρ 3 ∧
      pivotRate .directAbsolute p 4 1 η M κ K b ρ 2 ∧
      pivotRate .prepivotAbsolute p 6 2 η M κ K b ρ 4:=by
  exact and_congr (rate_iff .directUpper ep eu ..) (and_congr (rate_iff .calibratedUpper ep eu ..)
    (and_congr (rate_iff .directAbsolute ep eu ..) (rate_iff .prepivotAbsolute ep eu ..)))

end SelfNormalized.EmpiricalRankEvents
#print axioms SelfNormalized.EmpiricalRankEvents.four_rates_iff
