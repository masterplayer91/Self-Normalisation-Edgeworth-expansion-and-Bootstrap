import SelfNormalized.Section828Symbols
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


variable [NeZero p]

/-- The fitted correction tested against every deterministic rank cut. -/
structure RankModel (P:RowLaw p) (n:ℕ) (η B C:ℝ) (h:ℝ→Rows n p→ℝ) : Prop where
  meas : ∀t∈Icc η (1-η), Measurable (h t)
  bd : ∀t∈Icc η (1-η), ∀x, |h t x|≤B
  lip : ∀t∈Icc η (1-η), ∀s∈Icc η (1-η), ∀x, |h t x-h s x|≤B*|t-s|
  shift : ∀t∈Icc η (1-η),∀v∈Icc η (1-η),
    |∫x,h t x*((if rawRank x≤v then (1:ℝ) else 0)-v) ∂sample P n|≤C/(n:ℝ)^2
  change : ∀t∈Icc η (1-η),∀s∈Icc η (1-η),∀v∈Icc η (1-η),
    |∫x,(h t x-h s x)*((if rawRank x≤v then (1:ℝ) else 0)-v) ∂sample P n|≤C/(n:ℝ)^2*|t-s|

/-- On a single regular set the same correction follows the random level. -/
structure CloseModel (P:RowLaw p) (n:ℕ) (η A F L:ℝ) (h:ℝ→Rows n p→ℝ)
    (S:Set (Rows n p)):Prop where
  prob : (sample P n).real S≤L/(n:ℝ)^2
  near : ∀x∉S,∀t∈Icc η (1-η), |displacement t x-h t x|≤F*sixthWidth x
  size : ∀x∉S,∀t∈Icc η (1-η), |displacement t x|≤A*√(sixthWidth x)
  move : ∀x∉S,∀t∈Icc η (1-η),∀s∈Icc η (1-η),
    |displacement t x-displacement s x|≤A*√(sixthWidth x)*|t-s|+F*sixthWidth x

end SelfNormalized.TwoRunBounds.Pop
end
