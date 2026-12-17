import ActualDoubleCubic
import CubicContraction
import LinearizedRowDrift
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalCalibration EmpiricalGaussian GrowingGaussian

/-- The signed coverage correction in the parent fit is exactly n⁻¹ᐟ² times
the manuscript's expectation of a linear score times a correlation score. -/
theorem manuscript_bias_coefficient {p n:ℕ} [NeZero p] (P:RowLaw p)(a:ℝ){M:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M):
    let R:=correl P
    let H:Entries p:=fun i j=>criticalMark [i,j] (R,a)
    let f:=fittedDensity (R,a)
    biasCubic (parentFit (n:=n) P a)=(sqrt (n:ℝ))⁻¹ *
      ((∫y,(∑k,(∑l,H k l)*y k) *
        (∑i,∑j,H i j*(y i*y j-R i j*(y i^2+y j^2)/2)) ∂(P:Measure (Vec p)))/(2*f)):=by
  let R:=correl P
  let H:Entries p:=fun i j=>criticalMark [i,j] (R,a)
  let f:=fittedDensity (R,a)
  let m:=parentThird P
  let μ:Measure (Vec p):=P
  have m3:Integrable (fun x:Vec p=>‖x‖^3) μ:=by
    simpa only [← Real.rpow_natCast] using (EmpiricalEndpoint.norm_moment P (by norm_num) mom).1
  have im(i j k:Fin p):Integrable (fun y:Vec p=>y i*y j*y k) μ:=by
    apply m3.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    calc |y i| * |y j| * |y k| ≤ ‖y‖*‖y‖*‖y‖ :=by
           gcongr <;> apply OrdinaryCLT.abs_coord
         _=‖y‖^3:=by ring
  have unit(i):R i i=1:=(std i).2
  have ce:CubeDensityChart.corrEntries R=R:=by
    funext i j;simp [CubeDensityChart.corrEntries,EmpiricalGaussian.standardized,unit]
  have ft(i j k):fittedThird ((R,a),m) i j k=m i j k:=by simp [fittedThird,unit]
  have e:=cubic_contraction μ (fun y:Vec p=>y) (Matrix.of H) (Matrix.of R) f m im (fun _ _ _=>rfl)
  have scaled:=cubic_value_smul .bias (R,a) m (sqrt (n:ℝ))⁻¹
  change biasCubic ((R,a),(sqrt (n:ℝ))⁻¹ • m)=(sqrt (n:ℝ))⁻¹ * _
  change biasCubic ((R,a),(sqrt (n:ℝ))⁻¹ • m)=(sqrt (n:ℝ))⁻¹ * biasCubic ((R,a),m) at scaled
  rw [scaled]
  apply congrArg ((sqrt (n:ℝ))⁻¹ * ·)
  unfold biasCubic
  simp only [ft,ce]
  exact e.symm
/-- Coordinate derivative with respect to the upper corner, leaving the Gaussian
precision matrix fixed. -/
def cornerPartial {p:ℕ}(F:Tilt p→ℝ)(i:Fin p)(q:Tilt p):ℝ:=
  (fderiv ℝ F q) (0,axis i)

theorem one_mark_corner {p:ℕ}(F:Tilt p→ℝ)(q:Tilt p)(i:Fin p):
    jetMark F [i] q= -cornerPartial F i q:=by
  change (fderiv ℝ F q) (0,-axis i)= -((fderiv ℝ F q) (0,axis i))
  rw [show ((0:Entries p),-axis i) = -((0:Entries p),axis i) by simp,map_neg]

theorem two_marks_corner {p:ℕ}(F:Tilt p→ℝ)(q:Tilt p)(i j:Fin p):
    jetMark F [i,j] q=cornerPartial (cornerPartial F j) i q:=by
  have inner:jetMark F [j]=fun q=> -cornerPartial F j q:=funext (fun q=>one_mark_corner F q j)
  change (fderiv ℝ (jetMark F [j]) q) (0,-axis i)=_
  rw [inner,fderiv_neg,ContinuousLinearMap.neg_apply,
    show ((0:Entries p),-axis i) = -((0:Entries p),axis i) by simp,map_neg,neg_neg]
  rfl

/-- The fitted density is the sum of the positive-direction corner derivatives,
and the signed spatial second marks are the ordinary corner Hessian. -/
theorem manuscript_gaussian_derivatives {p:ℕ}(s:Entries p×ℝ):
    let F:=shiftedEvent (lowerShape p)
    let q:Tilt p:=(CubeDensityChart.invEntries (CubeDensityChart.corrEntries s.1),
      fun _=>upperScatterRadius s)
    fittedDensity s=(∑i,cornerPartial F i q) ∧
      ∀i j,criticalMark [i,j] s=cornerPartial (cornerPartial F j) i q:=by
  intro F q
  constructor
  · change -(∑i,jetMark F [i] q)=_
    simp only [one_mark_corner,Finset.sum_neg_distrib,neg_neg]
  · intro i j
    exact two_marks_corner F q i j

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.manuscript_bias_coefficient
#print axioms SelfNormalized.EmpiricalPrice.manuscript_gaussian_derivatives
