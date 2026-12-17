import SelfNormalized.Section827MixDamp
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  {f:X→ℝ} {v:X→ℂ}

theorem weighted_bound (fi:Integrable f μ) (fp:∀x,0≤f x)
    (v1:∀x,‖v x‖≤1):‖∫x,(f x:ℂ)*v x ∂μ‖≤∫x,f x ∂μ:=by
  refine norm_integral_le_of_norm_le fi (ae_of_all _ fun x=>?_ )
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fp x)]
  exact mul_le_of_le_one_right (fp x) (v1 x)

/-- Attenuation by a nonnegative weight bounded by one preserves at
least half the deficit of a unit-bounded complex mean. -/
theorem weighted_deficit (fi:Integrable f μ) (fp:∀x,0≤f x) (fs:∀x,f x≤1)
    (vm:Measurable v) (v1:∀x,‖v x‖≤1):
    ‖∫x,(f x:ℂ)*v x ∂μ‖≤(1+‖∫x,v x ∂μ‖)/2:=by
  have i:Integrable v μ:=(integrable_const (1:ℝ)).mono' vm.aestronglyMeasurable (ae_of_all _ v1)
  have w:Integrable (fun x=>(f x:ℂ)*v x) μ:=by
    refine fi.mono' (fi.ofReal.aestronglyMeasurable.mul vm.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fp x)]
    exact mul_le_of_le_one_right (fp x) (v1 x)
  have r:‖(∫x,v x ∂μ)-(∫x,(f x:ℂ)*v x ∂μ)‖≤1-∫x,f x ∂μ:=by
    rw [← integral_sub i w]
    have a:Integrable (fun x=>1-f x) μ:=(integrable_const _).sub fi
    have e:(fun x=>v x-(f x:ℂ)*v x)=(fun x=>↑(1-f x:ℝ)*v x):=by
      funext x;push_cast;ring
    rw [e]
    refine (weighted_bound a (fun x=>sub_nonneg.mpr (fs x)) v1).trans_eq ?_
    rw [integral_sub (integrable_const _) fi,integral_const,measureReal_univ_eq_one,one_smul]
  have l:=norm_sub_le (∫x,v x ∂μ) ((∫x,v x ∂μ)-(∫x,(f x:ℂ)*v x ∂μ))
  rw [sub_sub_cancel] at l
  linarith only [l,r,weighted_bound fi fp v1]

#print axioms weighted_deficit
end SelfNormalized.TwoRunBounds.Pop
end
