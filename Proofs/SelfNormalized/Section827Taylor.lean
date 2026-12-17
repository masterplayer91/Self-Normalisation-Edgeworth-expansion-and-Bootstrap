import SelfNormalized.Section827TaylorIntegral
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u v w : ℝ} {x y : ℂ}


/-- The retained odd term contains both the third numerator cumulant and
the numerator–scatter covariance. The bound is global in frequency. -/
theorem odd_taylor (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖(rowDiff ν s t-rowDiff ν (-s) t)/2-oddSymbol s t‖ ≤ (10:ℝ)^20*u^5:=by
  unfold rowDiff
  rw [neg_sq,sub_sub_sub_cancel_right]
  refine (Scaled.odd_integrated law hs ht).trans ?_
  have un:0≤u:=(abs_nonneg _).trans hs
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg un _)

/-- Subtracting the order-four term in the Gaussian reference leaves
an affine function of the fourth multiplier moment. -/
theorem even_taylor (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖(rowDiff ν s t+rowDiff ν (-s) t)/2-evenSymbol r s t‖ ≤ (10:ℝ)^20*u^6:=by
  let f:=phi (ν:Measure ℝ) (quadPhase s t)
  let g:=phi (ν:Measure ℝ) (quadPhase (-s) t)
  let z:ℂ:=(exp (-s^2/2):ℂ)
  have e:(rowDiff ν s t+rowDiff ν (-s) t)/2-evenSymbol r s t=
     ((f+g)/2-(Scaled.gaussPoly s+evenSymbol r s t))-(z-Scaled.gaussPoly s):=by
    unfold f g z rowDiff;rw [neg_sq];ring
  rw [e]
  refine (norm_sub_le ..).trans ((add_le_add (Scaled.even_integrated law hs ht)
    (Scaled.gauss_bound hs)).trans ?_)
  rw [mul_pow,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
#print axioms odd_taylor
#print axioms even_taylor

end SelfNormalized.TwoRunBounds
end
