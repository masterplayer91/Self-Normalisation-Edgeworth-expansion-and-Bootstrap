import SelfNormalized.Section827PopMoments
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem actual_meas (P:RowLaw p) (n:ℕ):Measurable (actual P n):=by
  have m:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>
    Complex.exp (↑(lin n y.1 y.2 + quad n y.1 y.2)*Complex.I)):=by
    unfold lin quad rawFeature;fun_prop
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem base_meas (P:RowLaw p) (n:ℕ):Measurable (base P n):=by
  have m:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>lin n y.1 y.2^2):=by
    unfold lin rawFeature;fun_prop
  have q:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>quad n y.1 y.2):=by
    unfold quad rawFeature;fun_prop
  have mv:Measurable (variance P n):=m.stronglyMeasurable.integral_prod_right'.measurable
  have md:Measurable (drift P n):=q.stronglyMeasurable.integral_prod_right'.measurable
  unfold base;fun_prop

#print axioms actual_meas
#print axioms base_meas
end SelfNormalized.TwoRunBounds.Pop
end
