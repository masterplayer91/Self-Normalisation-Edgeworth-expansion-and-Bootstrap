import MeasurePrimitive
import SixthReplacement
open MeasureTheory Set Function
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalCalibration
variable {E Ω:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The primitive-row experiment equals the manuscript's actual signed convolution
operator, for any coupling of the original and Gaussian marked rows. -/
theorem primitive_defect_eq (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (p:Measure.map (m.r true) μ=P)(g:Measure.map (m.r false) μ=G)(F:Test E)(k:ℕ):
    ((defect P G)^[k] F).value=(rowDiff μ m.r)^[k] F.value:=by
  have one(S:Test E):(defect P G S).value=rowDiff μ m.r S.value:=by
    ext x
    change (∫y,S.value (x+y) ∂P)-(∫y,S.value (x+y) ∂G)=_
    have sm:Measurable (fun t=>S.value (x+t)):=S.meas.comp (measurable_const.add measurable_id)
    rw [←p,←g,integral_map (me.r true).aemeasurable sm.aestronglyMeasurable,
      integral_map (me.r false).aemeasurable sm.aestronglyMeasurable]
    unfold rowDiff
    exact (integral_sub (S.integrable_comp μ (measurable_const.add (me.r true))) (S.integrable_comp μ (measurable_const.add (me.r false)))).symm
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate_succ_apply',iterate_succ_apply',one,ih]

theorem primitive_defect_bound (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (p:Measure.map (m.r true) μ=P)(g:Measure.map (m.r false) μ=G)(mt:MatchedPrimitives μ m)
    (iJ:∀a,Integrable (m.J a) μ)(k:ℕ)(S:Test E){H:ℝ}(h0:0≤H)
    (hf:ContDiff ℝ (3*k:ℕ) S.value)(bd:∀j≤3*k,∀x,‖iteratedFDeriv ℝ j S.value x‖≤H)(x:E):
    |((defect P G)^[k] S).value x|≤H*(∫y,m.Jsum y ∂μ)^k:=by
  rw [primitive_defect_eq μ m me P G p g]
  exact actual_iter_primitive μ m me mt iJ k h0 (jet_of_frechet hf bd) x

theorem four_defect_smooth (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (P G:Measure E)[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (p:Measure.map (m.r true) μ=P)(g:Measure.map (m.r false) μ=G)(mt:MatchedPrimitives μ m)
    (iJ:∀a,Integrable (m.J a) μ)(S:Test E){H h C:ℝ}(h0:0≤H)
    (hf:ContDiff ℝ 12 S.value)(bd:∀j≤12,∀x,‖iteratedFDeriv ℝ j S.value x‖≤H)
    (budget:(∫y,m.Jsum y ∂μ)≤C*h^3)(x:E):
    |((defect P G)^[4] S).value x|≤H*C^4*h^12:=by
  have q:=primitive_defect_bound μ m me P G p g mt iJ 4 S h0 hf bd x
  have z:0≤∫y,m.Jsum y ∂μ:=integral_nonneg (fun y=>m.Jsum_nonneg y)
  exact q.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z budget 4) h0).trans_eq (by ring))

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.four_defect_smooth
