import UniformScatterCube
import Mathlib.Topology.MetricSpace.Thickening
open MeasureTheory Metric Set Filter Real
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
/-- A single Taylor neighborhood and budget around a compact family. The
points off the covariance model need only lie in the ambient C² chart. -/
theorem uniform_local_tangent {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][ProperSpace E]
  (F:E→ℝ)(K:Set E)(kc:IsCompact K)(sm:∀s∈K,ContDiffAt ℝ 2 F s):
  ∃δ H:ℝ,0<δ ∧ 0≤H ∧ ∀s∈K,‖fderiv ℝ F s‖≤H ∧ ∀w:E,‖w‖≤δ →
      |F (s+w)-F s-(fderiv ℝ F s) w|≤H*‖w‖^2:=by
  let U:={v:E| ContDiffAt ℝ 2 F v}
  have uo:IsOpen U:=by rw [isOpen_iff_mem_nhds];intro x hx;exact (show ContDiffAt ℝ 2 F x from hx).eventually (by norm_num)
  obtain ⟨δ,dp,inc⟩:=kc.exists_cthickening_subset_open uo sm
  let V:=cthickening δ K
  have vc:IsCompact V:=kc.cthickening
  let L:=fderiv ℝ F
  let Hess:=fderiv ℝ L
  have c1(x:E)(xv:x∈V):ContDiffAt ℝ 1 L x:=(show ContDiffAt ℝ 2 F x from inc xv).fderiv_right (by norm_num)
  have c2(x:E)(xv:x∈V):ContDiffAt ℝ 0 Hess x:=(c1 x xv).fderiv_right (by norm_num)
  obtain ⟨H1,h1⟩:=vc.exists_bound_of_continuousOn (f:=L) (fun x hx=>(c1 x hx).continuousAt.continuousWithinAt)
  obtain ⟨H2,h2⟩:=vc.exists_bound_of_continuousOn (f:=Hess) (fun x hx=>(c2 x hx).continuousAt.continuousWithinAt)
  let H:=max (max H1 H2) 0
  have h0:0≤H:=le_max_right _ _
  have h1H:H1≤H:=(le_max_left _ _).trans (le_max_left _ _)
  have h2H:H2≤H:=(le_max_right _ _).trans (le_max_left _ _)
  refine ⟨δ,H,dp,h0,?_⟩
  intro s sk
  have bv:closedBall s δ⊆V:=closedBall_subset_cthickening sk _
  have sv:s∈V:=bv (mem_closedBall_self dp.le)
  refine ⟨?_,?_⟩
  · exact (h1 s sv).trans h1H
  intro w wd
  let D:=closedBall s ‖w‖
  have dv:D⊆V:=(closedBall_subset_closedBall wd).trans bv
  have sd:s∈D:=mem_closedBall_self (norm_nonneg _)
  have ed:s+w∈D:=by simp [D,mem_closedBall,dist_eq_norm]
  have hL(x:E)(v:x∈V):HasFDerivAt L (Hess x) x:=((c1 x v).differentiableAt (by norm_num)).hasFDerivAt
  have fD(x:E)(v:x∈V):HasFDerivAt F (L x) x:=((show ContDiffAt ℝ 2 F x from inc v).differentiableAt (by norm_num)).hasFDerivAt
  have bb(x:E)(v:x∈D):‖L x-L s‖≤H*‖w‖:=by
    have hz:= (convex_closedBall s ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx=>(hL x (dv hx)).hasFDerivWithinAt) (fun x hx=>(h2 x (dv hx)).trans h2H) sd v
    exact hz.trans (mul_le_mul_of_nonneg_left (show ‖x-s‖≤‖w‖ by simpa [D,mem_closedBall,dist_eq_norm] using v) h0)
  let G:=fun x:E=>F x-L s x
  have hd(x:E)(v:x∈D):HasFDerivAt G (L x-L s) x:=(fD x (dv v)).sub (L s).hasFDerivAt
  have val:‖G (s+w)-G s‖≤(H*‖w‖)*‖s+w-s‖:=
    (convex_closedBall s ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx=>(hd x hx).hasFDerivWithinAt) bb sd ed
  have di:G (s+w)-G s=F (s+w)-F s-L s w:=by dsimp [G];rw [map_add];ring
  rw [di,Real.norm_eq_abs,add_sub_cancel_left] at val
  exact val.trans_eq (by ring)
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.uniform_local_tangent
