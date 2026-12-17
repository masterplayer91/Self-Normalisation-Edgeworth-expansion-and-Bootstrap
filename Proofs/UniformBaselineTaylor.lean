import CompactTaylor
import Mathlib.Analysis.Asymptotics.Lemmas
open Real Filter Set MeasureTheory Metric Function Finset Asymptotics
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
theorem tangent_from_quadratic {f:ℝ→ℝ}{k C:ℝ}(e:∀ᶠ z:ℝ in 𝓝 0,|f z-z*k|≤C*z^2):
    f 0=0 ∧ HasDerivAt f k 0:=by
  have base:=e.self_of_nhds
  have zero:f 0=0:=by simpa using base
  have b:(fun z=>f z-z*k)=O[𝓝 0](fun z:ℝ=>z^2):=by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [e] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)] using hx
  have l:=b.trans_isLittleO (isLittleO_pow_pow (𝕜:=ℝ) (show 1<2 by decide))
  refine ⟨zero,hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  simpa only [zero,zero_add,sub_zero,smul_eq_mul,pow_one] using l

theorem uniform_centered_tangent {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (K:Set E)(hk:IsCompact K)(F:E×ℝ→ℝ)(k:E→ℝ)
    (reg:∀e∈K,ContDiffAt ℝ 2 F (e,0))
    (ref:∀e∈K,∃C:ℝ,∀ᶠ z:ℝ in 𝓝 0,|F (e,z)-z*k e|≤C*z^2):
    ∃C:ℝ,0≤C ∧ ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,|F (e,z)-z*k e|≤C*z^2:=by
  let W:=K ×ˢ ({0}:Set ℝ)
  have wc:IsCompact W:=hk.prod isCompact_singleton
  obtain ⟨d,C,dp,Cp,tay⟩:=EmpiricalPrice.compact_taylor F W wc (fun w hw=>by
    obtain ⟨e,t⟩:=w;obtain ⟨he,ht⟩:=hw;rw [mem_singleton_iff] at ht;change t=0 at ht;subst t;exact reg e he)
  refine ⟨C,Cp,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr dp) dp] with z hz
  intro e he
  obtain ⟨B,h⟩:=ref e he
  have ⟨base,tan⟩:=tangent_from_quadratic h
  have dt:HasDerivAt (fun u:ℝ=>(e,u)) (0,1) 0:=(hasDerivAt_const 0 e).prodMk (hasDerivAt_id 0)
  let L:=fderiv ℝ F (e,0)
  have x:HasDerivAt (fun u:ℝ=>F (e,u)) (L (0,1)) 0:=
    (reg e he).differentiableAt (by decide) |>.hasFDerivAt.comp_hasDerivAt 0 dt
  have xl:L (0,1)=k e:=x.unique tan
  have val:L (0,z)=z*k e:=by
    rw [←xl,show ((0:E),z)=z • ((0:E),(1:ℝ)) by simp, map_smul,smul_eq_mul]
  have pn:‖((0:E),z)‖=|z|:=by simp [Prod.norm_def,Real.norm_eq_abs]
  have r:‖((0:E),z)‖≤d:=by rw [pn];exact (abs_lt.mpr hz).le
  have h:=((tay (e,0) ⟨he,rfl⟩).2 (0,z) r)
  simpa only [Prod.mk_add_mk,add_zero,zero_add,base,sub_zero,pn,sq_abs,val,L] using h

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_centered_tangent
