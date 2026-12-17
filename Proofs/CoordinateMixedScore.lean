import MajorityScoreCore
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary BootstrapInterpolation Specification
variable {Ω:Type}[MeasurableSpace Ω]

theorem coordinate_mixed {p G:ℕ}(P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (X Z:Ω→Vec p)(mx:Measurable X)(mz:Measurable Z)(m j:ℕ)(h σ:ℝ)(A:Set (Vec p))(ma:MeasurableSet A)(x:Vec p):
    let V:=(coordMap p).symm
    let D:=P.map (fun v=>h • X v)
    let M:=Q.map (fun v=>h • Z v)
    let U:=P.map (fun v=>h • V (X v))
    let W:=Q.map (fun v=>h • V (Z v))
    let am:=(coordMap p).continuous.measurable ma
    let f:=step (coordinateNoise p G σ) (indicatorTest A ma)
    let g:=step (commonNoise p G σ) (indicatorTest ((coordMap p) ⁻¹' A) am)
    letI:IsProbabilityMeasure D:=isProbabilityMeasure_map (measurable_const.smul mx).aemeasurable
    letI:IsProbabilityMeasure M:=isProbabilityMeasure_map (measurable_const.smul mz).aemeasurable
    letI:IsProbabilityMeasure U:=isProbabilityMeasure_map (measurable_const.smul (V.continuous.measurable.comp mx)).aemeasurable
    letI:IsProbabilityMeasure W:=isProbabilityMeasure_map (measurable_const.smul (V.continuous.measurable.comp mz)).aemeasurable
    (mixed D M m j f).value x=(mixed U W m j g).value (V x):=by
  intro V D M U W am f g
  have v:=(coordMap p).symm.continuous.measurable
  have e:=mixed_score_integral P Q (fun y=>h • X y) (fun y=>h • Z y) (measurable_const.smul mx) (measurable_const.smul mz) f m j x
  have ev:=mixed_score_integral P Q (fun y=>h • V (X y)) (fun y=>h • V (Z y))
    (measurable_const.smul (v.comp mx)) (measurable_const.smul (v.comp mz)) g m j (V x)
  rw [e,ev]
  apply integral_congr_ae;filter_upwards with w
  let B:=fun i:Fin j ⊕ Fin (m-j)=>tagged (fun y=>h • V (X y)) (fun y=>h • V (Z y)) i (w i)
  have cl:(coordMap p) (V x+∑i,B i)=x+∑i,tagged (fun y=>h • X y) (fun y=>h • Z y) i (w i):=by
    simp only [map_add,map_sum,ContinuousLinearEquiv.apply_symm_apply,V];congr 1
  rw [←cl];exact coordinate_indicator σ A ma _

theorem mixed_interval {Ω E:Type}[MeasurableSpace Ω][NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
    (P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q](X Z:Ω→E)(mx:Measurable X)(mz:Measurable Z)
    (m j:ℕ)(N:Measure E)[IsProbabilityMeasure N](A:Set E)(am:MeasurableSet A)(x:E):
    let D:=P.map X
    let M:=Q.map Z
    letI:IsProbabilityMeasure D:=isProbabilityMeasure_map mx.aemeasurable
    letI:IsProbabilityMeasure M:=isProbabilityMeasure_map mz.aemeasurable
    let f:=step N (indicatorTest A am)
    0≤(mixed D M m j f).value x ∧ (mixed D M m j f).value x≤1:=by
  intro D M f
  have e:=mixed_score_integral P Q X Z mx mz f m j x
  rw [e]
  have b(z:E):0≤f.value z ∧ f.value z≤1:=by
    change 0≤(step N _).value z ∧ _;rw [step_indicator_probability];exact ⟨measureReal_nonneg,measureReal_le_one⟩
  let μ:=Measure.pi (tagged (I:=Fin j) (J:=Fin (m-j)) P Q)
  have mm(i:Fin j ⊕ Fin (m-j)):Measurable (tagged X Z i):=by cases i <;>first|exact mx|exact mz
  have yi:Measurable (fun w:(Fin j ⊕ Fin (m-j)→Ω)=>x+∑i,tagged X Z i (w i)):=by fun_prop (disch:=assumption)
  refine ⟨integral_nonneg (fun _=>(b _).1),?_⟩
  calc _ ≤ ∫_:Fin j ⊕ Fin (m-j)→Ω,(1:ℝ) ∂μ:=integral_mono (f.integrable_comp _ yi) (integrable_const _) (fun _=>(b _).2)
       _=1:=by simp [μ]
end SelfNormalized.OrdinaryCLT
