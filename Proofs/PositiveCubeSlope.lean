import CubeDensityChart
import EmpiricalGaussianSlope
open MeasureTheory ProbabilityTheory Set Finset Real Matrix Filter
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalCube EmpiricalGaussian

theorem diagonal_cube_chart {p:ℕ}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1){t:ℝ}(tp:0<t):
    diagonalCdf A true t=normalized p ((H,0),t):=by
  rw [←gaussian_cube_chart A H iv tp]
  have same:testSet (p:=p) true t=cube t:=by rfl
  unfold diagonalCdf
  rw [ProjectedSandwich.factorLaw_boundary _ _ (test_meas ..),same]

theorem positive_radius_gradient (p:ℕ)(A H:Mat (p+1))
    (iv:H*(A*A.transpose)=1) {l u t:ℝ} (lp:0<l)(up:0≤u)(tp:0<t)
    (lo:∀x,l*OperatorCylinder.qsize x≤GaussianOrthant.bil H x x)
    (hi:∀x,GaussianOrthant.bil H x x≤u*OperatorCylinder.qsize x):
    0<(fderiv ℝ (normalized (p+1)) ((H,0),t)) (0,1):=by
  let H':Entries (p+1):=H
  let F:=normalized (p+1)
  let point: (Entries (p+1)×Vec (p+1))×ℝ:=((H,0),t)
  let C:=floorDensity (p+1) l u (t+1)*((t/2)-(-(t/2)))^p
  have cp:0<C:=mul_pos (floorDensity_pos (p+1) lp) (pow_pos (by linarith) _)
  have dt:=congrArg Matrix.det iv
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at dt
  have dh:0<H.det:=by
    apply lt_of_not_ge;intro hb
    have z:=mul_nonpos_of_nonpos_of_nonneg hb (mul_self_nonneg A.det)
    rw [dt] at z;norm_num at z
  have fd:DifferentiableAt ℝ F point:=(normalized_smooth 1 point dh).differentiableAt (by norm_num)
  have dir:HasDerivAt (fun u:ℝ=>((H', (0:Vec (p+1))),u)) (0,1) t:=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h:HasDerivAt (fun w:ℝ=>F ((H,0),w)) ((fderiv ℝ F point) (0,1)) t:=fd.hasFDerivAt.comp_hasDerivAt t dir
  have cle:C≤(fderiv ℝ F point) (0,1):=by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h.tendsto_slope_zero_right
    have upper:∀ᶠ e:ℝ in 𝓝[>] 0,e<1:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),upper] with ε ε0 ε1
    have ep:0<ε:=ε0
    have sv:=slope_on_band p A H iv lp up (B:=t+1) (L:=t) (U:=t+1) (v:= -(t/2)) (w:=t/2)
      (by linarith) lo hi true (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
      (fun z hz=>by simp only [if_true];exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      (fun _=>tp.le) t ⟨le_rfl,by linarith⟩ (t+ε) ⟨by linarith,by linarith⟩ (by linarith)
    rw [diagonal_cube_chart A H iv (by linarith : 0<t+ε),diagonal_cube_chart A H iv tp] at sv
    change C ≤ ε⁻¹*(F ((H,0),t+ε)-F ((H,0),t))
    rw [←div_eq_inv_mul];apply (le_div_iff₀ ep).2
    simpa only [add_sub_cancel_left, F,C] using sv
  exact cp.trans_le cle
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.positive_radius_gradient
