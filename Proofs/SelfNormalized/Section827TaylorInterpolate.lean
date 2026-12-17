import SelfNormalized.Section823RunBracket
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p:ℕ} [NeZero p] {x:Rows n p} {η a A B d:ℝ}

/-- Interpolate the two fitted corrections at fourth moment one, before
applying the rank bracket. The laws are never compared as measures. -/
theorem jet_interpolate (h:ℝ→ℝ→ℝ)
    (ep:0<η) (eu:η<1/2) (cent:a∈Icc η (1-η))
    (an:0≤A) (bn:0≤B) (dp:0<d) (sm:d≤fitRadius η A B)
    (aff:(8*h 3 a-5*h (21/5) a)/3=h 1 a)
    (fit:∀(ν:ProbabilityMeasure ℝ)(r:ℝ),runPair ν r →
      |h r a|≤A*√d ∧
      (∀b∈Icc (η/2) (1-η/2),|h r b-h r a|≤A*√d*|b-a|) ∧
      (∀b∈Icc (η/2) (1-η/2),|fittedRankCDF ν x b-(b+h r b)|≤B*d)):
    |(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3
          -(a-h 1 a)|≤cutoffCost A B*d:=by
  let f:=fun b=>(7*h 3 b-5*h (21/5) b)/2
  let g:=fun b=>5*(h (21/5) b-h 3 b)/6
  have rep:RankExpansion x η a d A B f g:=by
    intro ν r law
    have eq:(fun t=>f t + r*g t)=h r:=by
      funext t
      unfold f g
      rcases law with ⟨_,rfl⟩|⟨_,rfl⟩ <;> ring
    dsimp only
    have hit:=fit ν r law
    rw [←eq] at hit
    exact hit
  have eq:f a+g a=h 1 a:=by
    rw [←aff]
    unfold f g
    ring
  rw [←eq]
  exact run_cutoff_of_cdfs x f g ep eu cent an bn dp sm rep

end SelfNormalized.TwoRunBounds
end
