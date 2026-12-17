import RowOmissionVariation
import CompactSmoothGerm
open Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One constant works over all normalized omitted rows in a compact
set, as well as compact nuisance scatter and central-level parameters. -/
theorem uniform_omission_variation (i j:ℕ)(K:Set E)(hk:IsCompact K){F:((ℝ×E)×ℝ)×ℝ→ℝ}
    (sF:∀x∈K,ContDiffAt ℝ (i+j+1:ℕ) F (((0,x),0),0)):
    ∃C:ℝ,0≤C ∧ ∀ᶠ z:ℝ in 𝓝 0,∀x∈K,|paramRows i j F (z,x)-paramRows i j F (0,x)|≤C*|z|:=by
  let ι:=fun x:E=>((((0:ℝ),x),(0:ℝ)),(0:ℝ))
  have ic:Continuous ι:=((continuous_const.prodMk continuous_id).prodMk continuous_const).prodMk continuous_const
  obtain ⟨G,O,sG,oO,sub,eq⟩:=compact_germ (ι '' K) (hk.image ic) (i+j+1) (by rintro _ ⟨x,hx,rfl⟩;exact sF x hx)
  let H:=paramRows i j G
  have sh:ContDiff ℝ 1 H:=param_rows_smooth i j 1 sG
  let D:=fun w:ℝ×E=>(fderiv ℝ H w) (1,0)
  have dc:Continuous D:=(sh.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,bnd⟩:=(isCompact_Icc.prod hk).exists_bound_of_continuousOn (f:=D) (s:=Icc (-1:ℝ) 1 ×ˢ K) dc.continuousOn
  have reg:∀ᶠ z:ℝ in 𝓝 0,∀x∈K,(((z,x),(0:ℝ)),(0:ℝ))∈O:=by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt.eventually (oO.mem_nhds (sub (mem_image_of_mem ι hx)))
  have eqAt(z:ℝ)(x:E)(b:(((z,x),(0:ℝ)),(0:ℝ))∈O):H (z,x)=paramRows i j F (z,x):=by
    apply coefficient_congr
    have t:Continuous (fun w:RowPlane=>(((z,x),w.1),w.2)):=(continuous_const.prodMk continuous_fst).prodMk continuous_snd
    filter_upwards [t.continuousAt.eventually (oO.mem_nhds b)] with w hw;exact eq hw
  have base(x:E)(hx:x∈K):H (0,x)=paramRows i j F (0,x):=eqAt 0 x (sub (mem_image_of_mem ι hx))
  refine ⟨max M 0,le_max_right ..,?_⟩
  have zn:Icc (-1:ℝ) 1∈𝓝 0:=Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [reg,zn] with z rz sz
  intro x hx;rw [←eqAt z x (rz x hx),←base x hx]
  have d(t:ℝ):HasDerivAt (fun v:ℝ=>H (v,x)) (D (t,x)) t:=
    by
      have dd:HasFDerivAt H (fderiv ℝ H (t,x)) (t,x):=(sh.differentiable (by simp) (t,x)).hasFDerivAt
      exact dd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have z0:(0:ℝ)∈Icc (-1:ℝ) 1:=by constructor <;> norm_num
  have h:=(convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun v:ℝ=>H (v,x)) (f':=fun t=>D (t,x))
    (fun t _=>(d t).hasDerivWithinAt) (fun t ht=>(bnd (t,x) ⟨ht,hx⟩).trans (le_max_left M 0)) z0 sz
  simpa [Real.norm_eq_abs] using h
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.uniform_omission_variation
