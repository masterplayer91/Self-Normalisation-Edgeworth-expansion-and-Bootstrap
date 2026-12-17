import SubcriticalMarks
namespace SelfNormalized.SubcriticalDimension
open Filter Real DeletedGaussianTail Specification FractionalCalibration
open scoped Topology
noncomputable section
/-- Consequences of the paper's dimension window at Gaussian intensity one.
Here the total sample size is m+1. -/
theorem rates (p:ℕ→ℕ) (x:ℕ→ℝ) {q:ℝ} (hq:3<q) (hp:Tendsto p atTop atTop)
 (quant:∀ᶠ m in atTop,(p m:ℝ)*Q (x m)=1)
 (dim:Tendsto (fun m:ℕ=>(ell (p m))^3/((m+1:ℕ):ℝ)) atTop (𝓝 0)):
 Tendsto x atTop atTop ∧ Tendsto (fun m:ℕ=>(m:ℝ)/(x m)^4) atTop atTop ∧
 Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)*intensity q (x m) m) atTop (𝓝 0) ∧
 Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)*intensity q (x m) m/tailScale (m+1) (p m) q) atTop (𝓝 (2^(q/2)/2)) := by
 obtain ⟨hx,hs⟩:=ExtremeQuantileScale.scale p x hp quant
 have inv:=(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
 have plus:=inv.const_add 1
 rw [add_zero] at plus
 have h:=((hs.pow 3).mul dim).mul plus
 rw [mul_zero,zero_mul] at h
 have six:Tendsto (fun m:ℕ=>(x m)^6/(m:ℝ)) atTop (𝓝 0):=by
  apply h.congr'
  filter_upwards [hp.eventually_gt_atTop 0,eventually_gt_atTop 0] with m pm mm
  have pos:0<ell (p m):=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p m by exact_mod_cast pm)]
  have mp:0<(m:ℝ):=by exact_mod_cast mm
  have m1:0<(m:ℝ)+1:=by positivity
  dsimp;push_cast;field_simp [mp.ne',m1.ne',pos.ne'];ring
 have four:Tendsto (fun m:ℕ=>(x m)^4/(m:ℝ)) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ six
  filter_upwards [hx.eventually_ge_atTop 1] with m xm
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ xm (by decide:4≤6)) (Nat.cast_nonneg _)
 have big':Tendsto (fun m:ℕ=>(m:ℝ)/(x m)^4) atTop atTop:=by
  have pos:∀ᶠ m:ℕ in atTop,0<(x m)^4/(m:ℝ):=by
    filter_upwards [hx.eventually_gt_atTop 0,eventually_gt_atTop 0] with m xm mm
    exact div_pos (pow_pos xm _) (by exact_mod_cast mm)
  have H:=tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨four,pos⟩)
  simpa [Function.comp_def,inv_div] using H
 exact ⟨hx,big',SubcriticalMarks.vanishing x hq six,calibrated p x q hp quant⟩
end
end SelfNormalized.SubcriticalDimension
#print axioms SelfNormalized.SubcriticalDimension.rates
