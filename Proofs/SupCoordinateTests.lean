import CompactCommonNoise
open MeasureTheory Set Finset Function
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary BootstrapInterpolation Experiments Specification
def coordMap (p:ℕ) := EuclideanSpace.equiv (Fin p) ℝ
def coordinateNoise (p G:ℕ)(σ:ℝ):Measure (Vec p):=(commonNoise p G σ).map (coordMap p)
instance (p G:ℕ)(σ:ℝ):IsProbabilityMeasure (coordinateNoise p G σ):=isProbabilityMeasure_map (coordMap p).continuous.measurable.aemeasurable

theorem coordinate_indicator {p G:ℕ}(σ:ℝ)(A:Set (Vec p))(ma:MeasurableSet A)(x:EV p):
    (step (coordinateNoise p G σ) (indicatorTest A ma)).value ((coordMap p) x)=
      (step (commonNoise p G σ) (indicatorTest ((coordMap p) ⁻¹' A) ((coordMap p).continuous.measurable ma))).value x:=by
  rw [step_indicator_probability,step_indicator_probability]
  have m:MeasurableSet {z:Vec p | coordMap p x+z∈A}:=(measurable_const.add measurable_id) ma
  unfold coordinateNoise;rw [map_measureReal_apply (coordMap p).continuous.measurable m]
  congr 1

theorem pull_smooth_test {p r:ℕ}(F:Test (EV p)){K:ℝ}(k0:0≤K)(sm:ContDiff ℝ r F.value)
    (jet:∀j≤r,∀x,‖iteratedFDeriv ℝ j F.value x‖≤K):
    ∃S:Test (Vec p),(∀x,S.value x=F.value ((coordMap p).symm x)) ∧ ContDiff ℝ r S.value ∧
      ∀j≤r,∀x,‖iteratedFDeriv ℝ j S.value x‖≤K*(max 1 ‖(coordMap p).symm.toContinuousLinearMap‖)^r:=by
  let T:Vec p→L[ℝ] EV p:=(coordMap p).symm.toContinuousLinearMap
  let S:Test (Vec p):={value:=F.value ∘ T,meas:=F.meas.comp T.continuous.measurable,bounded:=by obtain ⟨k,b⟩:=F.bounded;exact ⟨k,fun y=>b _⟩}
  refine ⟨S,fun _=>rfl,sm.comp T.contDiff,?_⟩
  intro j jr x
  change ‖iteratedFDeriv ℝ j (F.value ∘ T) x‖≤_
  rw [T.iteratedFDeriv_comp_right sm x (by exact_mod_cast jr)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  gcongr
  · exact jet _ jr _
  · exact (pow_le_pow_left₀ (norm_nonneg T) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) jr)
end SelfNormalized.OrdinaryCLT
