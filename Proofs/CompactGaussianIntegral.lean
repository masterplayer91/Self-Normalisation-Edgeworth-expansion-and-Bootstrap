import AllOrderIntegral
open MeasureTheory Set Filter Real Metric
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
universe u
variable {E S:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Arbitrary finite-order differentiation of a parametric integral on a
fixed compact set. No quantitative derivative hypothesis is imposed on
the integrand. Bounds on every compact parameter neighborhood follow by
continuity after differentiating. -/
theorem compact_parametric (μ:Measure E) [IsLocallyFiniteMeasure μ] (K:Set E)
    (compact:IsCompact K)(r:ℕ):
    ∀{F:Type u}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
      (f:E×S→F), ContDiff ℝ r f → ContDiff ℝ r (fun s=>∫z in K,f (z,s) ∂μ):=by
  induction r with
  | zero =>
    intro F _ _ _ f cf
    apply contDiff_zero.mpr
    apply continuous_parametric_integral_of_continuous (μ:=μ) _ compact
    exact cf.continuous.comp continuous_swap
  | succ r ih =>
    intro F _ _ _ f cf
    let R:=ShapeInverse.partialMap f
    have rc:ContDiff ℝ r R:=ShapeInverse.partial_smooth f cf
    let D:=fun s:S=>∫z in K,R (z,s) ∂μ
    have dc:ContDiff ℝ r D:=ih R rc
    refine (contDiff_succ_iff_hasFDerivAt (n:=r)).mpr ⟨D,dc,?_⟩
    intro s
    have dr(z:E)(t:S):HasFDerivAt (fun v=>f (z,v)) (R (z,t)) t:=
      ((cf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasFDerivAt
    obtain ⟨C,bound⟩:=(compact.prod (isCompact_closedBall s 1)).exists_bound_of_continuousOn rc.continuous.continuousOn
    have fm(t:S):Continuous (fun z:E=>f (z,t)):=cf.continuous.comp (continuous_id.prodMk continuous_const)
    have rm(t:S):Continuous (fun z:E=>R (z,t)):=rc.continuous.comp (continuous_id.prodMk continuous_const)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ.restrict K) (bound:=fun _=>C)
      (by norm_num:(0:ℝ)<1) (Eventually.of_forall (fun t=>(fm t).aestronglyMeasurable))
      ((fm s).continuousOn.integrableOn_compact compact) (rm s).aestronglyMeasurable _
      (integrableOn_const.mpr (Or.inr compact.measure_lt_top)) (ae_of_all _ fun z t _=>dr z t)
    apply (ae_restrict_iff' compact.measurableSet).mpr
    exact ae_of_all _ (fun z hz t ht=>bound (z,t) ⟨hz,ball_subset_closedBall ht⟩)
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.compact_parametric
