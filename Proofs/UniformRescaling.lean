import RescaleLiftGap
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Specification Experiments EmpiricalRankEvents

/-- Positive changes of measurement units preserve the supremum of the actual
coverage errors on the entire central interval, including empirical ties. -/
theorem uniform_error_scale {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p)(d:Vec p)(pd:∀i,0<d i)
    (j:Method){η:ℝ}(ep:0<η)(el:η≤1/2):
    uniformError (scaleLaw d P) (rule (n:=n) j η) η=uniformError P (rule (n:=n) j η) η:=by
  unfold uniformError
  apply congrArg sSup
  apply Set.image_congr
  intro a ha
  rw [positive_scale_coverage P d pd j ep el ha]
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.uniform_error_scale
