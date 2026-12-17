import MaskMixing
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped Classical ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir
variable {I E:Type*}[Fintype I][MeasurableSpace E]

theorem active_card (m:I→Bool) : Fintype.card (active m)=countM m:=by
  classical
  change Fintype.card {i:I // m i=true}=_
  rw [Fintype.card_subtype]
  change (univ.filter (fun i=>m i=true)).card=∑i,if m i then 1 else 0
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_filter (s:=univ) (fun i:I=>m i=true) (fun _=>(1:ℕ)))

theorem weight_finite (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(x:I→Bool):
    weight μ S x≠⊤:=by unfold weight;exact ENNReal.prod_ne_top (fun i _=>measure_ne_top _ _)

theorem real_marked (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)
    (sm:∀i,MeasurableSet (S i))(A:Set (I→E))(am:MeasurableSet A):
    (Measure.pi μ).real A=∑mask,(weight μ S mask).toReal*(conditioned μ S mask).real A:=by
  letI(mask:I→Bool):IsProbabilityMeasure (conditioned μ S mask):=Measure.pi.instIsProbabilityMeasure _
  have x:=congrArg ENNReal.toReal (marked_probability μ S sm A am)
  have all(mask:I→Bool):weight μ S mask * conditioned μ S mask A≠⊤:=ENNReal.mul_ne_top (weight_finite μ S mask) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun mask _=>all mask)] at x
  simpa only [measureReal_def,ENNReal.toReal_mul] using x

theorem total_mask_mass (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(sm:∀i,MeasurableSet (S i)):
    ∑m:I→Bool,(weight μ S m).toReal=1:=by
  letI(mask:I→Bool):IsProbabilityMeasure (conditioned μ S mask):=Measure.pi.instIsProbabilityMeasure _
  simpa using (real_marked μ S sm univ .univ).symm
end SelfNormalized.EmpiricalOrdinary.AnyBand
