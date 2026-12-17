import SelfNormalized.Section826BoxCanonical
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open scoped Topology ContDiff
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_derivative_bound (L:E→L[ℝ] F) (hL:‖L‖≤1) (a:F) (x:E) {f:F→ℝ}
    (sm:ContDiffAt ℝ m f (a+L x)):
    ‖iteratedFDeriv ℝ m (fun t=>f (a+L t)) x‖ ≤ ‖iteratedFDeriv ℝ m f (a+L x)‖:=by
  let g:=fun z=>f (a+z)
  have st:ContDiffAt ℝ m g (L x):=sm.comp _ (contDiffAt_const.add contDiffAt_id)
  let S:={z | ContDiffAt ℝ m g z}
  have so:IsOpen S:=by
    rw [isOpen_iff_mem_nhds];intro z hz
    exact (show ContDiffAt ℝ m g z from hz).eventually (by simp)
  have ss:ContDiffOn ℝ m g S:=fun _ hz=>(show ContDiffAt ℝ m g _ from hz).contDiffWithinAt
  have ht:=L.iteratedFDerivWithin_comp_right ss so.uniqueDiffOn
    (so.preimage L.continuous).uniqueDiffOn (x:=x) st (i:=m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ (so.preimage L.continuous) (show x∈L ⁻¹' S from st),
    iteratedFDerivWithin_of_isOpen _ so (show L x∈S from st)] at ht
  change ‖iteratedFDeriv ℝ m (g ∘ L) x‖≤_
  rw [ht]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  have q:(∏ _i:Fin m, ‖L‖)≤1:=Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>hL)
  refine (mul_le_of_le_one_right (norm_nonneg _) q).trans_eq ?_
  unfold g
  rw [iteratedFDeriv_comp_add_left]

theorem translate_derivative_bound {f:E→ℝ} {x:E} (sm:ContDiffAt ℝ m f x)
    {s:ℝ} (hs:|s|≤1):
    ‖iteratedFDeriv ℝ m (fun t=>f t+s) x‖≤‖iteratedFDeriv ℝ m f x‖+1:=by
  rw [iteratedFDeriv_add_apply' sm (contDiffAt_const (c:=s))]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  by_cases h:m=0
  · subst m;rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs];exact hs
  simp [iteratedFDeriv_const_of_ne h]

#print axioms affine_derivative_bound

end SelfNormalized.TwoRunBounds
end
