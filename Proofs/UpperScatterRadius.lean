import UpperQuantileChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

theorem precisionRadius_smooth {p:ℕ}(r:ℕ)(rp:1≤r)(A:M (p+1))(unit:∀i,gram A i i=1)
    {κ K a η:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    ContDiffAt ℝ r upperPrecisionRadius (((gram A)⁻¹: M (p+1)),a):=by
  let J:= (gram A)⁻¹
  have inv:=covariance_precision_bounds (gram A) (sym_gram A) kp Kp (fun z=>(sp z).1) (fun z=>(sp z).2)
  obtain ⟨C,_,est⟩:=corr_critical p false ep eu kp Kp
  let z:=critical A false a
  have atA:ortCdf (J,z)=a:=(chart_at_law A J inv.1 z).trans ((est A A unit unit sp sp 0 le_rfl (fun i j=>by simp) a ha a ha).1)
  have ds:=ortCdf_smooth J z (inv_pos.mpr Kp) inv.2.2.1 r
  have dF:HasDerivAt (fun t:ℝ=>ortCdf (J,t)) ((fderiv ℝ ortCdf (J,z)) (0,1)) z:=
    (ds.differentiableAt (by exact_mod_cast rp)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const _ _).prodMk (hasDerivAt_id z))
  have d1:=threshold_curve (fun _=>A) 0 (by simp) kp Kp sp (fun i j=>by simpa using hasDerivAt_const (0:ℝ) (gram A i j)) z 1
  simp only [covBoundary,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,one_mul,add_zero,mul_one] at d1
  have dA:HasDerivAt (diagonalCdf A false) (thresholdDensity A z) z:=by
    have dz:HasDerivAt (fun t:ℝ=>diagonalCdf A false (z+t)) (thresholdDensity A z) (z-z):=by simpa using d1
    have h:=HasDerivAt.comp (h:=fun w:ℝ=>w-z) z dz ((hasDerivAt_id z).sub_const z)
    have e (w:ℝ):z+(w-z)=w:=by ring
    simpa only [Function.comp_def,mul_one,e] using h
  have nd:(fderiv ℝ ortCdf (J,z)) (0,1)≠0:=by
    have h:HasDerivAt (fun t:ℝ=>ortCdf (J,t)) (thresholdDensity A z) z:=by simp_rw [chart_at_law A J inv.1];exact dA
    rw [dF.unique h];exact (density_positive A kp Kp sp z).ne'
  obtain ⟨q,hq,_,right,_⟩:=CubeTensorMoments.critical_radius_ift ortCdf (J,z) r rp ds nd
  rw [atA] at hq right
  apply hq.congr_of_eventuallyEq
  filter_upwards [right,local_shape_integrable J a (inv_pos.mpr Kp) inv.2.2.1] with w hw iw
  change Rank.lowerQuantile (fun t=>ortCdf (w.1,t)) w.2=q w
  rw [←hw];exact exact_own_level (strict_positive_shape (Matrix.of w.1) iw) _

/-- All orders for the actual one-sided Gaussian central critical value as the
raw scatter varies. The function on the left is defined on the ambient matrix
space of entries. Thus its derivatives are Fréchet derivatives and may be used
in full-data plug-in Taylor expansions. -/
theorem scatterRadius_smooth {p:ℕ}(r:ℕ)(rp:1≤r)(A:M (p+1))(S:Entries (p+1))
    (pos:∀i,0<S i i)(cov:gram A=Matrix.of (CubeDensityChart.corrEntries S))
    {κ K a η:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    ContDiffAt ℝ r upperScatterRadius (S,a) ∧ upperScatterRadius (S,a)=critical A false a:=by
  let R:=gram A
  obtain ⟨iv,_,lo,hi⟩:=covariance_precision_bounds R (sym_gram A) kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have dt:R.det≠0:=by
    have q:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_one] at q
    intro e;rw [e,mul_zero] at q;exact zero_ne_one q
  have dg(i):R i i=1:=by
    change gram A i i=1;rw [cov];simp only [CubeDensityChart.corrEntries,standardized,Matrix.of_apply]
    rw [←sq,sq_sqrt (pos i).le,div_self (pos i).ne']
  have h:=precisionRadius_smooth r rp A dg kp Kp sp ep eu ha
  have cv:R=Matrix.of (CubeDensityChart.corrEntries S):=cov
  have e:=radius_at_law A R⁻¹ iv a
  rw [cv] at dt e
  rw [cov] at h
  refine ⟨h.comp (S,a) ?_,e⟩
  exact (((CubeDensityChart.inv_smooth r dt).comp S (CubeDensityChart.corr_smooth r pos)).comp (S,a) contDiffAt_fst).prodMk contDiffAt_snd

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.scatterRadius_smooth
