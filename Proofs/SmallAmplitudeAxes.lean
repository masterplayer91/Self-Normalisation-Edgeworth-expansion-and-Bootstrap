import MarkedJetTransfer
import NativeAmplitudeBudget
import LiftedPhysicalRows
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open CubeTensorMoments CubeDensityChart
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
set_option maxHeartbeats 500000

theorem ampOp_small (v:RowShape E)(w t:ℝ)(f:E→ℝ)(x:E)(sm:|w*t|≤1):
    ampOp v w t f x=f (x+rowCurve v (w*t)):=by
  have h:w*t∈Metric.closedBall (0:ℝ) amplitudeBump.rIn:=by simpa [amplitudeBump,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_mul] using sm
  simp [ampOp,liftedAmplitude,amplitudeBump.one_of_mem_closedBall h]

theorem small_clock (w:ℝ):∀ᶠ t:ℝ in 𝓝 0,|w*t|≤1:=by
  have c:Continuous (fun t:ℝ=>|w*t|):=by fun_prop
  exact (c.continuousAt.eventually (Iio_mem_nhds (by simp))).mono (fun t ht=>le_of_lt ht)

theorem one_lift_germ (v:RowShape E)(w:ℝ)(f:E→ℝ):
    rowPlanePath (liftedAmplitude v w f) ((0:E),(0:ℝ)) ((0:E),w) 0=ᶠ[𝓝 0]
      (fun t:RowPlane=>f (rowCurve v (w*t.1))):=by
  have tr:Tendsto (fun t:RowPlane=>t.1) (𝓝 0) (𝓝 0):=continuous_fst.continuousAt.tendsto
  filter_upwards [tr.eventually (small_clock w)] with t ht
  have e:(axisPoint ((0:E),(0:ℝ)) ((0:E),w) 0 0 t.1 t.2 0)=((0:E),w*t.1):=by
    simp [axisPoint,smul_eq_mul,mul_comm]
  rw [rowPlanePath,e]
  simpa [ampOp] using ampOp_small v w t.1 f 0 ht

theorem pair_lift_germ (a b:RowShape E)(u v:ℝ)(f:E→ℝ):
    rowPlanePath (twoAmplitudeLift a b u v f) (origin₂ 0) (ax₂₁ u) (ax₂₂ v)=ᶠ[𝓝 0]
      (fun t:RowPlane=>f (rowCurve a (u*t.1)+rowCurve b (v*t.2))):=by
  have l:Tendsto Prod.fst (𝓝 (0:RowPlane)) (𝓝 0):=continuous_fst.continuousAt.tendsto
  have r:Tendsto Prod.snd (𝓝 (0:RowPlane)) (𝓝 0):=continuous_snd.continuousAt.tendsto
  filter_upwards [l.eventually (small_clock u),r.eventually (small_clock v)] with t ht hr
  rw [rowPlanePath,physical_pair_axes,ampOp_small _ _ _ _ _ ht,ampOp_small _ _ _ _ _ hr,zero_add]

theorem triple_lift_germ (a b c:RowShape E)(u v w:ℝ)(f:E→ℝ):
    (fun x:Fin 3→ℝ=>threeAmplitudeLift a b c u v w f
      (axisPoint (origin₃ 0) (ax₃₁ u) (ax₃₂ v) (ax₃₃ w) (x 0) (x 1) (x 2)))=ᶠ[𝓝 0]
      (fun t=>f (rowCurve a (u*t 0)+rowCurve b (v*t 1)+rowCurve c (w*t 2))):=by
  have coord(i:Fin 3):Tendsto (fun t:Fin 3→ℝ=>t i) (𝓝 0) (𝓝 0):=(continuous_apply i).continuousAt.tendsto
  filter_upwards [(coord 0).eventually (small_clock u),(coord 1).eventually (small_clock v),(coord 2).eventually (small_clock w)] with t tu tv tw
  rw [physical_triple_axes,ampOp_small _ _ _ _ _ tu,ampOp_small _ _ _ _ _ tv,ampOp_small _ _ _ _ _ tw,zero_add]

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.triple_lift_germ
