import SelfNormalized.Section826ChartAffine
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1800000
open scoped Topology ContDiff
variable {n m k p : ℕ}

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_along (L:E→L[ℝ] F) (hL:‖L‖≤1) (x:E) {f:F→ℂ}
    (sm:ContDiffAt ℝ m f (L x)):
    ‖iteratedFDeriv ℝ m (fun t=>f (L t)) x‖ ≤ ‖iteratedFDeriv ℝ m f (L x)‖:=by
  let S:={z | ContDiffAt ℝ m f z}
  have so:IsOpen S:=by
    rw [isOpen_iff_mem_nhds];intro z hz
    exact (show ContDiffAt ℝ m f z from hz).eventually (by simp)
  have ss:ContDiffOn ℝ m f S:=fun _ hz=>(show ContDiffAt ℝ m f _ from hz).contDiffWithinAt
  have ht:=L.iteratedFDerivWithin_comp_right ss so.uniqueDiffOn
    (so.preimage L.continuous).uniqueDiffOn (x:=x) sm (i:=m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ (so.preimage L.continuous) (show x∈L ⁻¹' S from sm),
    iteratedFDerivWithin_of_isOpen _ so (show L x∈S from sm)] at ht
  change ‖iteratedFDeriv ℝ m (f ∘ L) x‖≤_
  rw [ht]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  have q:(∏ _i:Fin m, ‖L‖)≤1:=Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>hL)
  exact mul_le_of_le_one_right (norm_nonneg _) q

theorem jet_restrict_lip {h:E×F→ℂ} {t:E} {a b:F} {S:Set F} {L:ℝ}
    (cv:Convex ℝ S) (ha:a∈S) (hb:b∈S) (_ln:0≤L)
    (sm:∀u∈S, ContDiffAt ℝ (m+1:ℕ) h (t,u))
    (bd:∀u∈S, ‖iteratedFDeriv ℝ (m+1) h (t,u)‖ ≤ L) :
    ‖iteratedFDeriv ℝ m (fun x=>h (x,a)-h (x,b)) t‖ ≤ L*‖a-b‖:=by
  let T:=({t}:Set E) ×ˢ S
  have ct:Convex ℝ T:=(convex_singleton t).prod cv
  have diff:∀y∈T, DifferentiableAt ℝ (iteratedFDeriv ℝ m h) y:=by
    rintro ⟨t',u⟩ ⟨ht,hu⟩
    change t'=t at ht
    subst t'
    have q:ContDiffAt ℝ 1 (iteratedFDeriv ℝ m h) (t,u):=
      (sm u hu).iteratedFDeriv_right (by simp [add_comm])
    exact q.differentiableAt le_rfl
  have bound:∀y∈T, ‖fderiv ℝ (iteratedFDeriv ℝ m h) y‖ ≤ L:=by
    rintro ⟨t',u⟩ ⟨ht,hu⟩
    change t'=t at ht
    subst t'
    rw [norm_fderiv_iteratedFDeriv]
    exact bd u hu
  have mv:=ct.norm_image_sub_le_of_norm_fderiv_le diff bound
    (show (t,b)∈T from ⟨rfl,hb⟩) (show (t,a)∈T from ⟨rfl,ha⟩)
  let i:=ContinuousLinearMap.inl ℝ E F
  have le:‖i‖≤1:=by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro y
    change ‖(y,(0:F))‖≤_
    simp [Prod.norm_def]
  let g:=fun (v:F) (x:E×F)=>h ((0,v)+x)
  have gs (v:F) (hv:v∈S) :ContDiffAt ℝ m (g v) (i t):=by
    have eq:(0,v)+i t=(t,v):=by simp [i]
    have cont:ContDiffAt ℝ m h ((0,v)+i t):=by
      rw [eq]
      exact (sm v hv).of_le (by exact_mod_cast Nat.le_succ m)
    exact cont.comp _ (contDiffAt_const.add contDiffAt_id)
  have k:=jet_along i le t ((gs a ha).sub (gs b hb))
  have tr : ‖iteratedFDeriv ℝ m (fun x=>g a x - g b x) (i t)‖ ≤ L*‖a-b‖:=by
    rw [show (fun x=>g a x-g b x)=fun x=>g a x+ -(g b x) from rfl,
      iteratedFDeriv_add_apply' (gs a ha) (gs b hb).neg]
    change ‖iteratedFDeriv ℝ m (g a) (i t) + iteratedFDeriv ℝ m (-(g b)) (i t)‖ ≤ _
    rw [iteratedFDeriv_neg_apply]
    unfold g
    rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left]
    simpa [i,Prod.norm_def, sub_eq_add_neg] using mv
  simpa [g,i] using k.trans tr

#print axioms jet_restrict_lip

end SelfNormalized.TwoRunBounds
end
