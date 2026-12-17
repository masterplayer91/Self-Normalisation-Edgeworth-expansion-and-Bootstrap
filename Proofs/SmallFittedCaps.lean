import TwoSixthFitWindows
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary EmpiricalEndpoint OrdinaryCLT EmpiricalTube TrueBoundedComponent EmpiricalTwoBands EmpiricalRankEvents EmpiricalMoments

/-- An arbitrarily small support radius grows by at most four when the actual
empirical rows are centered and their coordinates standardized. Two levels
therefore need at most sixteen times the original cap. -/
theorem small_fitted_cap {p n:ℕ}[NeZero n]{D:ℝ}(dp:0≤D)(x:Rows n p)(good:fitDomain D x):
    ∀ᵐ y ∂(standardizedFitted x (varianceScale x):Measure (Vec p)),‖y‖≤4*D*sqrt n:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have avg:‖fittedMean x‖≤D*sqrt n:=by
    rw [fittedMean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np)]
    have s:=norm_sum_le (s:=univ) (f:=fun i=>x i)
    have a: (∑i:Fin n,‖x i‖)≤∑_:Fin n,D*sqrt n :=sum_le_sum (fun i _ => good.2 i)
    have c:=mul_le_mul_of_nonneg_left (s.trans a) (inv_nonneg.mpr np.le)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ np.ne',one_mul] using c
  change ∀ᵐ y ∂(indexLaw n).map (cubeRows x), ‖y‖≤_
  apply (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
  apply ae_of_all _;intro k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
  have id:centered x k j=x k j-fittedMean x j:=by dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  have h:|x k j-fittedMean x j|≤D*sqrt n+D*sqrt n:=by
    exact (abs_sub ..).trans (add_le_add ((abs_coord _ _).trans (good.2 k)) ((abs_coord _ _).trans avg))
  have ds:|varianceScale x j|≤2:=by rw [abs_of_nonneg (by dsimp [varianceScale];positivity)];exact (good.1.2 j).2
  change |varianceScale x j * centered x k j|≤_
  rw [abs_mul,id]
  exact (mul_le_mul ds h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.small_fitted_cap
