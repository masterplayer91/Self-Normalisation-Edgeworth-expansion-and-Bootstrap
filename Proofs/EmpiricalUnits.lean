import EmpiricalRankLaws
open MeasureTheory Set
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalRankEvents
open Experiments EmpiricalCalibration FiniteEmpiricalQuantile Specification

def units {p:ℕ}(d:Vec p)(y:Vec p):Vec p:=fun j=>d j*y j
def reunit {n p:ℕ}(d:Vec p)(x:Rows n p):Rows n p:=fun i=>units d (x i)

theorem units_measurable {p:ℕ}(d:Vec p):Measurable (units d):=by unfold units;fun_prop
def scaleLaw {p:ℕ}(d:Vec p)(P:RowLaw p):RowLaw p:=P.map (units_measurable d).aemeasurable

private theorem selected_reunit {n p:ℕ}(d:Vec p)(x:Rows n p)(k:Labels n):
    selected (reunit d x) k = reunit d (selected x k):=by
  ext i j
  simp only [reunit,units,selected,centered,←Finset.mul_sum]
  ring

private theorem maximum_reunit {n p:ℕ}[NeZero p](s:Target)(d:Vec p)
    (nd:∀j,d j≠0)(pos:s=.upper → ∀j,0<d j)(x:Rows n p):
    maximum s (reunit d x)=maximum s x:=by
  have cn j:columnNorm (reunit d x) j=|d j| *columnNorm x j:=by
    simp only [columnNorm,reunit,units,mul_pow,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have eq j:component (reunit d x) j=(d j/|d j|)*component x j:=by
    simp only [component,cn,reunit,units,←Finset.mul_sum];ring
  unfold maximum
  congr 1;funext j
  cases s with
  | upper => simp [coordScore,eq,abs_of_pos (pos rfl j),nd]
  | absolute=>simp [coordScore,eq,abs_mul,abs_div,abs_ne_zero.mpr (nd j)]

private theorem singleRank_reunit {n p:ℕ}[NeZero n][NeZero p](s:Target)(d:Vec p)
    (nd:∀j,d j≠0)(pos:s=.upper→∀j,0<d j)(x:Rows n p):
    leftRank s (reunit d x)=leftRank s x:=by
  apply mass_congr;intro i
  change maximum s (selected (reunit d x) i)<maximum s (reunit d x) ↔ _
  rw [selected_reunit,maximum_reunit s d nd pos,maximum_reunit s d nd pos]
  rfl

private theorem incl_reunit {n p:ℕ}[NeZero n][NeZero p](d:Vec p)
    (nd:∀j,d j≠0)(x:Rows n p):empiricalRank (reunit d x)=empiricalRank x:=by
  apply mass_congr;intro i
  change maximum .absolute (selected (reunit d x) i)≤maximum .absolute (reunit d x) ↔ _
  simp only [selected_reunit,maximum_reunit .absolute d nd (by simp)]
  rfl

/-- For two-sided rules the columns may be independently reflected. All four
rules are invariant under arbitrary positive changes of marginal units. -/
theorem pivot_reunit {n p:ℕ}[NeZero n][NeZero p](j:Method)(η:ℝ)(d:Vec p)
    (nd:∀k,d k≠0)(pos:j=.directUpper ∨ j=.calibratedUpper → ∀k,0<d k)(x:Rows n p):
    pivot j η (reunit d x)=pivot j η x:=by
  cases j with
  | directUpper=>exact singleRank_reunit _ d nd (fun _=>pos (Or.inl rfl)) x
  | directAbsolute=>exact singleRank_reunit _ d nd (by simp) x
  | prepivotAbsolute=>
    unfold pivot nestedStrictRank;apply mass_congr;intro i
    change empiricalRank (selected (reunit d x) i)<empiricalRank (reunit d x) ↔ _
    rw [selected_reunit,incl_reunit d nd,incl_reunit d nd];rfl
  | calibratedUpper=>
    have allpos:Target.upper=.upper → ∀j,0<d j:=fun _=>pos (Or.inr rfl)
    have m:nestedInclusiveRank .upper (reunit d x)=nestedInclusiveRank .upper x:=by
      apply mass_congr;intro i
      change leftRank .upper (selected (reunit d x) i)≤leftRank .upper (reunit d x) ↔ _
      rw [selected_reunit,singleRank_reunit _ d nd allpos,singleRank_reunit _ d nd allpos];rfl
    simp only [pivot,protectedRank,m,singleRank_reunit _ d nd allpos]

theorem pivotLaw_reunit {n p:ℕ}[NeZero n][NeZero p](j:Method)(η:ℝ)(d:Vec p)
    (nd:∀k,d k≠0)(pos:j=.directUpper ∨ j=.calibratedUpper → ∀k,0<d k)(P:RowLaw p):
    pivotLaw j η n (scaleLaw d P)=pivotLaw j η n P:=by
  have mp:MeasurePreserving (reunit (n:=n) d) (Measure.pi (fun _:Fin n=>(P:Measure (Vec p))))
      (Measure.pi (fun _:Fin n=>(scaleLaw d P:Measure (Vec p)))):=by
    apply measurePreserving_pi;intro i
    exact ⟨units_measurable d,rfl⟩
  unfold pivotLaw
  rw [←mp.map_eq,Measure.map_map (pivot_measurable _ _) mp.measurable]
  congr 1
  funext x;exact pivot_reunit j η d nd pos x

end SelfNormalized.EmpiricalRankEvents
#print axioms SelfNormalized.EmpiricalRankEvents.pivotLaw_reunit
