import NewtonRow

open MeasureTheory Set
noncomputable section
namespace SelfNormalized.BootstrapInterpolation

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]

/-- A bounded Borel test, including indicators of nonlinear fitted faces. -/
structure Test (E:Type*) [MeasurableSpace E] where
  value : E → ℝ
  meas : Measurable value
  bounded : ∃ b:ℝ,∀x,|value x|≤b

@[ext] theorem Test.extfun (f g:Test E)(e:∀x,f.value x=g.value x):f=g:=by
  cases f;cases g;congr;exact funext e

def indicatorTest (A:Set E)(m:MeasurableSet A):Test E where
  value:=A.indicator (fun _=>1)
  meas:=measurable_const.indicator m
  bounded:=⟨1,fun x=>by by_cases h:x∈A <;>simp [h]⟩

def difference (f g:Test E):Test E where
  value:=fun x=>f.value x-g.value x
  meas:=f.meas.sub g.meas
  bounded:=by obtain ⟨b,hb⟩:=f.bounded;obtain ⟨c,hc⟩:=g.bounded
              exact ⟨b+c,fun x=>(abs_sub _ _).trans (add_le_add (hb x) (hc x))⟩

theorem Test.integrable_comp {X:Type*}[MeasurableSpace X](f:Test E)(μ:Measure X)[IsFiniteMeasure μ]
    {y:X→E}(my:Measurable y):Integrable (fun x=>f.value (y x)) μ:=by
  obtain ⟨b,bd⟩:=f.bounded
  exact (integrable_const (μ:=μ) b).mono' (f.meas.comp my).aestronglyMeasurable (ae_of_all _ fun x=>by
      simpa only [Real.norm_eq_abs] using bd (y x))

def step (μ:Measure E)[IsProbabilityMeasure μ](f:Test E):Test E where
  value:=fun x=>∫y,f.value (x+y) ∂μ
  meas:=by have h:Measurable (fun z:E×E=>f.value (z.1+z.2)):=f.meas.comp (measurable_fst.add measurable_snd)
           exact h.stronglyMeasurable.integral_prod_right'.measurable
  bounded:=by
    obtain ⟨b,bd⟩:=f.bounded
    refine ⟨b,fun x=>?_⟩
    have bound:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun y:E=>f.value (x+y)) (C:=b)
       (ae_of_all _ fun z=>by simpa only [Real.norm_eq_abs] using bd (x+z))
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using bound

theorem step_difference (μ:Measure E)[IsProbabilityMeasure μ](f g:Test E):
    step μ (difference f g)=difference (step μ f) (step μ g):=by
  ext x
  exact integral_sub (f.integrable_comp μ (measurable_const.add measurable_id)) (g.integrable_comp μ (measurable_const.add measurable_id))

theorem step_comm (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν](f:Test E):
    step μ (step ν f)=step ν (step μ f):=by
  ext x
  change (∫y,∫z,f.value (x+y+z) ∂ν ∂μ)=(∫z,∫y,f.value (x+z+y) ∂μ ∂ν)
  have hi:Integrable (Function.uncurry (fun (y z:E)=>f.value (x+y+z))) (μ.prod ν):=
    f.integrable_comp _ ((measurable_const.add measurable_fst).add measurable_snd)
  rw [integral_integral_swap hi]
  simp only [add_right_comm x]

end SelfNormalized.BootstrapInterpolation
