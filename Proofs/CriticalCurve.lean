import GaussianThreshold
import GaussianBiasContraction
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder EmpiricalCalibration

/-- Actual lower-quantile derivative, simultaneously in level and correlation.
The only path regularity is on covariance entries and the scalar target level.
The inverse and its derivative are identified at the ordinary population quantile. -/
theorem critical_curve {p:ℕ}(D:ℝ→M (p+1))(H:M (p+1))(sym:H.transpose=H)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram (D 0)) κ K)
    (diag:∀ᶠ t in 𝓝 (0:ℝ),∀i,gram (D t) i i=1)
    (dh:∀i j,HasDerivAt (fun t=>gram (D t) i j) (H i j) 0)
    (a:ℝ→ℝ){v:ℝ}(da:HasDerivAt a v 0){η:ℝ}(ep:0<η)(eu:η≤1/2)(ha:a 0∈Icc η (1-η)):
    let z:=critical (D 0) false (a 0)
    HasDerivAt (fun t=>critical (D t) false (a t)) ((v-covBoundary (D 0) H z)/thresholdDensity (D 0) z) 0:=by
  intro z
  let c:=(v-covBoundary (D 0) H z)/thresholdDensity (D 0) z
  let b(t:ℝ):=diagonalCdf (D t) false (z+t*c)
  have f0:=density_positive (D 0) kp Kp sp z
  have db:HasDerivAt b v 0:=by
    have h:=threshold_curve D H sym kp Kp sp dh z c
    convert h using 1
    rw [show c*thresholdDensity (D 0) z=v-covBoundary (D 0) H z from div_mul_cancel₀ _ f0.ne'];ring
  obtain ⟨C0,_,est0⟩:=corr_critical p false ep eu kp Kp
  have diag0:=mem_of_mem_nhds diag
  have b0:b 0=a 0:=by
    simpa [b] using (est0 (D 0) (D 0) diag0 diag0 sp sp 0 le_rfl (fun i j=>by simp) (a 0) ha (a 0) ha).1
  obtain ⟨C,_,est⟩:=corr_critical p false (half_pos ep) (by linarith:η/2≤1/2) (half_pos kp) (add_pos Kp (half_pos kp))
  have hcen:a 0∈Ioo (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  have acab:∀ᶠ t in 𝓝 (0:ℝ),a t∈Ioo (η/2) (1-η/2):=da.continuousAt (isOpen_Ioo.mem_nhds hcen)
  have bcab:∀ᶠ t in 𝓝 (0:ℝ),b t∈Ioo (η/2) (1-η/2):=db.continuousAt (isOpen_Ioo.mem_nhds (b0 ▸ hcen))
  have dg:HasDerivAt (fun t:ℝ=>z+t*c) c 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add z
  apply flat_trans (g:=fun t:ℝ=>z+t*c) (b:=fun t=>a t-b t) (C:=C) (by simp [b0]) (by simpa using da.sub db) _ dg
  filter_upwards [diag,local_spectrum (fun t=>gram (D t)) kp sp (fun i j=>(dh i j).continuousAt),acab,bcab] with t ht st at_ bt
  have inv:critical (D t) false (b t)=z+t*c:=exact_own_level (strict_one_cdf (D t) (half_pos kp) (add_pos Kp (half_pos kp)) st) _
  have q:=(est (D t) (D t) ht ht st st 0 le_rfl (fun i j=>by simp) (a t) ⟨at_.1.le,at_.2.le⟩ (b t) ⟨bt.1.le,bt.2.le⟩).2
  simpa only [inv,add_zero] using q

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.critical_curve
