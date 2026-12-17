import EmpiricalTwoBands
import EmpiricalMaxAtoms
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments EmpiricalTwoBands EmpiricalProbability Specification EmpiricalRankEvents EmpiricalCalibration
variable {n p:ℕ}[NeZero n]
theorem label_product (n:ℕ)[NeZero n]:
    Measure.pi (fun _:Fin n=>indexLaw n)=resamplingLaw n:=by
  apply Measure.ext_of_singleton
  intro a
  conv_lhs=>rw [←Set.univ_pi_singleton a,Measure.pi_pi]
  simp only [indexLaw,resamplingLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,Fintype.card_fun,Fintype.card_fin,prod_const,card_univ,Nat.cast_pow,ENNReal.inv_pow]
def fitted (x:Rows n p):Measure (Vec p):=(indexLaw n).map (centered x)
instance fitted_prob (x:Rows n p):IsProbabilityMeasure (fitted x):=
  isProbabilityMeasure_map (measurable_of_finite (centered x)).aemeasurable

theorem fitted_exact (x:Rows n p)(E:Set (Rows n p))(mE:MeasurableSet E):
    empirical x E=(Measure.pi (fun _:Fin n=>fitted x)).real E:=by
  have mp:MeasurePreserving (selected x) (resamplingLaw n) (Measure.pi fun _:Fin n=>fitted x):=by
    rw [←label_product]
    exact measurePreserving_pi _ _ (f:=fun _:Fin n=>centered x) (fun _=>⟨measurable_of_finite _,rfl⟩)
  rw [←show (resamplingLaw n).real (selected x ⁻¹' E)=(Measure.pi fun _:Fin n=>fitted x).real E from congrArg ENNReal.toReal (mp.measure_preimage mE.nullMeasurableSet)]
  rw [←integral_indicator_one (mE.preimage mp.measurable),Occupancy.integral_resampling_eq_avg]
  unfold empirical Occupancy.avg
  simp only [Fintype.card_fun,Fintype.card_fin,Pi.one_apply,Nat.cast_pow]
  rfl

theorem fitted_bounded (x:Rows n p){B:ℝ}(bd:∀i,‖centered x i‖≤B):∀ᵐ y ∂fitted x,‖y‖≤B:=
  (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).mpr (Filter.Eventually.of_forall bd)

/-- The actual strict/inclusive rank difference is the atom at the observed
data-dependent maximum. This links the finite-band concentration inequality
directly to row resampling with replacement. -/
theorem rank_jump [NeZero p](s:Target)(x:Rows n p):
    empirical x {y|maximum s y≤maximum s x}-leftRank s x =
    (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum s y=maximum s x}:=by
  let L:=Measure.pi fun _:Fin n=>fitted x
  have lo:MeasurableSet {y:Rows n p|maximum s y<maximum s x}:=measurableSet_lt (maximum_measurable s) measurable_const
  have eq:MeasurableSet {y:Rows n p|maximum s y=maximum s x}:=measurableSet_eq_fun (maximum_measurable s) measurable_const
  have le:MeasurableSet {y:Rows n p|maximum s y≤maximum s x}:=measurableSet_le (maximum_measurable s) measurable_const
  change empirical x _-empirical x _=_
  rw [fitted_exact x _ le,fitted_exact x _ lo]
  change L.real _-L.real _=L.real _
  rw [show {y:Rows n p|maximum s y≤maximum s x}={y|maximum s y<maximum s x}∪{y|maximum s y=maximum s x} by ext y;change maximum s y≤maximum s x ↔ _;exact le_iff_lt_or_eq,
      measureReal_union _ eq]
  · ring
  · exact Set.disjoint_left.mpr (fun y (hy:maximum s y<maximum s x) (hy':maximum s y=maximum s x)=>hy.ne hy')

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.fitted_exact
#print axioms SelfNormalized.EmpiricalTube.rank_jump
