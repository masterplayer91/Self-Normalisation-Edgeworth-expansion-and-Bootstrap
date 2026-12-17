import SelfNormalized.Section826BoxCDF
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)
variable [NeZero p] {b ρ M η T D C U c L S : ℝ}

def BoxCDFControl (w:NumSpace p→ℂ) (k:ℕ) (H S C:ℝ) (x:Rows n p):Prop:=
  ∀(ν:ProbabilityMeasure ℝ), ν=runOneLaw ∨ ν=runTwoLaw →
  ∀b∈Ioo (0:ℝ) 1, ∀ D:ℝ,0<D →
  ∀(χ:ScatterSpace p→ℝ) (ψ:ScatterSpace p→NumSpace p),
    (∀t,χ t∈Icc (0:ℝ) 1) →
    (∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ ψ t=exactWidth x b t) →
    SmoothBand 4 k n H (boxProfile w χ (inset n ψ)) →
    SmoothBand 4 k n H (boxProfile w χ (outset n ψ)) →
    let e:=(C+scatterCost p S D)*sixthWidth x
    predictionBox n w χ (inset n ψ) ν x-e ≤ fittedRankCDF ν x b ∧
    fittedRankCDF ν x b ≤ predictionBox n w χ (outset n ψ) ν x+e

/-- The same good event and the same multiplier in Fourier space apply at
every rank b, under both bootstrap laws, and for all admissible charts.
The outer probability of failure is at most L/n². -/
theorem simultaneous_sandwich (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (hm:momentBound P 6 M) (hn:0≤H) (k:ℕ):
    ∃ S L C:ℝ,0<S ∧ 0<L ∧ 0<C ∧ ∀ n:ℕ, ∀ [NeZero n],
    ∃w:NumSpace p→ℂ, Continuous w ∧ (∀s,‖w s‖≤1) ∧
    (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
      {x | ¬BoxCDFControl w k H S C x} ≤ L/(n:ℝ)^2:=by
  obtain ⟨S,L,sp,lp,high⟩ := size_upper_rate P M hm
  obtain ⟨c,Z,cp,zp,err⟩ := third_order_expansion P gap bp ru hm
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p cp hn 4 k
  obtain ⟨C,pp,exc⟩ := err U up (4 * firstOrder p k)
  obtain ⟨T,tp,kern⟩:=kernel_exists p
  refine ⟨S,L+Z,T+C,sp,by positivity,by positivity,?_⟩
  intro n _
  obtain ⟨w,K,q⟩:=kern n (NeZero.pos _)
  refine ⟨w,q.wc,q.bd,?_⟩
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (high n) (exc n)))
  intro x bad
  by_cases big:S≤∑ i, normalizedSize x i^2
  · exact Or.inl big
  right
  intro reg
  apply bad
  intro ν law t ht D dp χ ψ clip hit lo hi
  exact prediction_sandwich q tp.le sp.le dp (le_of_not_ge big) reg (wt n)
    law ht.1 ht.2 χ ψ clip hit lo hi

#print axioms simultaneous_sandwich

end SelfNormalized.TwoRunBounds
end
