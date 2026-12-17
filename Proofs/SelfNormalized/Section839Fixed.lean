import SelfNormalized.Section839Price
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

/-- The window coefficient is determined before the two sieve
constants are chosen. This monotonicity avoids circular choices. -/
theorem reduced_bill (hn:0≤H) (rn:0≤r) (lb:1≤L) (wu:Response.weight≤U)
    {ι:Type*} [Fintype ι] (w:Weights ι p) (F:Matrix (Fin p) (Fin p) ℝ) (x:Rows n p)
    (l R:ℝ):
    bill R H r (jointWeights F l 1 Response.weight w) x ≤
    bill R H r (jointWeights F l L U w) x:=by
  unfold bill
  refine add_le_add le_rfl (sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (col_nn hn rn _ _))
  unfold jointWeights paddedAt
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  unfold coeff
  apply sum_le_sum
  intro J _
  split_ifs
  · apply mul_le_mul _ (cover_order le_rfl Response.wpos wu F J)
      (cover_nn (padded_nn F l) Response.wpos J)
    · have:=zero_le_one.trans lb
      unfold schedule
      positivity
    · unfold schedule
      exact mul_le_mul_of_nonneg_right lb (by positivity)
  · exact le_rfl
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
