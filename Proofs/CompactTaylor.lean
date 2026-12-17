import UpperScatterRadius
import Mathlib.Topology.MetricSpace.Thickening
open MeasureTheory Set Real Filter Metric Finset
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniform *finite displacement* Taylor bound on a fixed neighborhood
of a compact set. Both the gradient and the quadratic remainder constant
are obtained from C² on the set, and no bounds are supplied as inputs. -/
theorem compact_taylor (f:E→ℝ)(K:Set E)(hc:IsCompact K)(hf:∀x∈K,ContDiffAt ℝ 2 f x):
 ∃d C:ℝ,0<d ∧ 0≤C ∧ ∀x∈K,‖fderiv ℝ f x‖≤C ∧
  ∀h:E,‖h‖≤d → |f (x+h)-f x-(fderiv ℝ f x) h|≤C*‖h‖^2:=by
  let U:= {x:E | ContDiffAt ℝ 2 f x}
  have uo:IsOpen U:=isOpen_iff_mem_nhds.mpr (fun x hx=>ContDiffAt.eventually hx (by norm_num))
  obtain ⟨d1,h1,inc⟩:=hc.exists_cthickening_subset_open uo hf
  obtain ⟨d2,h2,ib⟩:=hc.exists_isCompact_cthickening
  let d:=min d1 d2
  let V:=cthickening d K
  have dp:0<d:=lt_min h1 h2
  have vsub:V⊆U:=(cthickening_mono (min_le_left ..) K).trans inc
  have cv:IsCompact V:=ib.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right ..) K)
  let D:=fderiv ℝ f;let D2:=fderiv ℝ D
  have c1(x)(hx:x∈V):ContDiffAt ℝ 1 D x:=(show ContDiffAt ℝ 2 f x from vsub hx).fderiv_right (by norm_num)
  have c2(x)(hx:x∈V):ContinuousAt D2 x:=((c1 x hx).fderiv_right (m:=0) (by norm_num)).continuousAt
  have b1:∃B:ℝ,∀x∈V,‖D x‖≤B:=by apply cv.exists_bound_of_continuousOn;exact (fun x hx=>(c1 x hx).continuousAt.continuousWithinAt)
  have c2r:ContinuousOn (fun x=>‖D2 x‖) V:=fun x hx=>((continuous_norm (E:=E→L[ℝ] E→L[ℝ]ℝ)).continuousAt.comp (c2 x hx)).continuousWithinAt
  have b2:∃L:ℝ,∀x∈V,‖D2 x‖≤L:=by
    obtain ⟨L,q⟩:=cv.exists_bound_of_continuousOn c2r;exact ⟨L,fun x hx=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (D2 x))] using q x hx⟩
  obtain ⟨B,mB⟩:=b1;obtain ⟨L,mL⟩:=b2
  let C:=max 0 (max B L)
  have C0:0≤C:=le_max_left ..;have BC:B≤C:=(le_max_left ..).trans (le_max_right ..);have LC:L≤C:=(le_max_right ..).trans (le_max_right ..)
  refine ⟨d,C,dp,C0,?_⟩
  intro x hx
  have xv:x∈V:=self_subset_cthickening K hx
  refine ⟨(mB x xv).trans BC,?_⟩
  intro h hh
  let Bx:=closedBall x ‖h‖
  have ins:Bx⊆V:=fun y hy=>mem_cthickening_of_dist_le y x d K hx (hy.trans hh)
  have bx:x∈Bx:=mem_closedBall_self (norm_nonneg _)
  have bh:x+h∈Bx:=by simp [Bx,Metric.mem_closedBall,dist_eq_norm]
  have db(y)(hy:y∈Bx):‖D y-D x‖≤C*‖h‖:=by
    have m:‖D y-D x‖≤C*‖y-x‖:=Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(c1 w (ins hw)).differentiableAt le_rfl) (fun w hw=>(mL w (ins hw)).trans LC) (convex_closedBall x ‖h‖) bx hy
    exact m.trans (mul_le_mul_of_nonneg_left (show ‖y-x‖≤‖h‖ by simpa only [Bx,Metric.mem_closedBall,dist_eq_norm] using hy) C0)
  let g:E→ℝ:=fun y=>f y-(D x) y
  have dg(y)(hy:y∈Bx):HasFDerivAt g (D y-D x) y:=
    ((show ContDiffAt ℝ 2 f y from vsub (ins hy)).differentiableAt (by norm_num)).hasFDerivAt.sub (D x).hasFDerivAt
  have m:‖g (x+h)-g x‖≤(C*‖h‖)*‖(x+h)-x‖:=Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy=>(dg y hy).differentiableAt) (fun y hy=>by rw [(dg y hy).fderiv];exact db y hy) (convex_closedBall x ‖h‖) bx bh
  simpa only [g,Real.norm_eq_abs,map_add,add_sub_cancel_left,show f (x+h)-(D x x+D x h)-(f x-D x x)=f (x+h)-f x-D x h by ring,←mul_assoc,pow_two] using m

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.compact_taylor
