import PrimitivePair
open MeasureTheory Set Function
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω W:Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace W] [AddCommMonoid E] [MeasurableAdd₂ E]

/-- The signed difference of two shifts sharing any coupling of their row laws. -/
def rowDiff (μ:Measure Ω)(r:Bool→Ω→E)(f:E→ℝ)(x:E):ℝ:=
 ∫y,f (x+r true y)-f (x+r false y) ∂μ

theorem param_row_meas (μ:Measure Ω)[IsProbabilityMeasure μ](r:Bool→Ω→E)(mr:∀a,Measurable (r a))
    {F:W→E→ℝ}(mF:Measurable (Function.uncurry F)):
    Measurable (fun z:W×E=>rowDiff μ r (F z.1) z.2):=by
  have h(a:Bool):Measurable (fun c:(W×E)×Ω=>F c.1.1 (c.1.2+r a c.2)):=
    mF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add ((mr a).comp measurable_snd)))
  exact (h true|>.sub (h false)).stronglyMeasurable.integral_prod_right'.measurable

theorem param_iter_meas (μ:Measure Ω)[IsProbabilityMeasure μ](r:Bool→Ω→E)(mr:∀a,Measurable (r a))
    {F:W→E→ℝ}(mF:Measurable (Function.uncurry F))(k:ℕ):
    Measurable (fun z:W×E=>(rowDiff μ r)^[k] (F z.1) z.2):=by
  induction k with
  | zero=>exact mF
  | succ k ih=>simp only [iterate_succ_apply'];exact param_row_meas μ r mr (F:=fun w=>(rowDiff μ r)^[k] (F w)) ih

theorem rowIter_bounded (μ:Measure Ω)[IsProbabilityMeasure μ](r:Bool→Ω→E){f:E→ℝ}{C:ℝ}
    (bd:∀x,|f x|≤C)(k:ℕ)(x:E): |(rowDiff μ r)^[k] f x| ≤ 2^k*C:=by
  induction k generalizing x with
  | zero=>simpa using bd x
  | succ k ih=>
    rw [iterate_succ_apply',rowDiff,←Real.norm_eq_abs]
    have h:=norm_integral_le_of_norm_le_const (μ:=μ)
      (f:=fun y=>(rowDiff μ r)^[k] f (x+r true y)-(rowDiff μ r)^[k] f (x+r false y))
      (C:=2*(2^k*C)) (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs];apply (abs_sub _ _).trans;linarith [ih (x+r true y),ih (x+r false y)]))
    simp only [measureReal_univ_eq_one,mul_one] at h; rw [pow_succ];exact h.trans_eq (by ring)

theorem param_iter_integral (μ:Measure Ω)(ν:Measure W)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (r:Bool→Ω→E)(mr:∀a,Measurable (r a)){F:W→E→ℝ}(mF:Measurable (Function.uncurry F))
    (B:W→ℝ)(iB:Integrable B ν)(bd:∀w x,|F w x|≤B w)(k:ℕ)(x:E):
    (rowDiff μ r)^[k] (fun z=>∫w,F w z ∂ν) x=∫w,(rowDiff μ r)^[k] (F w) x ∂ν:=by
  induction k generalizing x with
  | zero=>rfl
  | succ k ih=>
    simp only [iterate_succ_apply',rowDiff]
    let K(w:W)(z:E):=(rowDiff μ r)^[k] (F w) z
    have hm:Measurable (Function.uncurry K):=param_iter_meas μ r mr mF k
    have ifix(z:E):Integrable (fun w=>K w z) ν:=by
      apply (iB.const_mul ((2:ℝ)^k)).mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      filter_upwards with w;exact rowIter_bounded μ r (bd w) k z
    have mj(a:Bool):Measurable (fun v:Ω×W=>K v.2 (x+r a v.1)):=
      hm.comp (measurable_snd.prodMk (measurable_const.add ((mr a).comp measurable_fst)))
    have ij(a:Bool):Integrable (fun v:Ω×W=>K v.2 (x+r a v.1)) (μ.prod ν):=by
      have L:Integrable (fun v:Ω×W=>(2:ℝ)^k*B v.2) (μ.prod ν):=by
        simpa only [one_mul] using ((integrable_const (μ:=μ) (1:ℝ)).mul_prod iB).const_mul ((2:ℝ)^k)
      apply L.mono' (mj a).aestronglyMeasurable;filter_upwards with v
      exact rowIter_bounded μ r (bd v.2) k _
    simp_rw [ih]
    change (∫y,(∫w,K w (x+r true y) ∂ν)-(∫w,K w (x+r false y) ∂ν) ∂μ)=_
    simp_rw [←integral_sub (ifix _) (ifix _)]
    exact integral_integral_swap ((ij true).sub (ij false))

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.param_iter_integral
