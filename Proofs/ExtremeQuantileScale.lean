import UpperTailAtExtreme
namespace SelfNormalized.ExtremeQuantileScale
open Filter Real DeletedGaussianTail CriticalProducts Specification
open scoped Topology
noncomputable section
theorem scale (p:ℕ→ℕ) (x:ℕ→ℝ) (hp:Tendsto p atTop atTop)
 (quant:∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=1) :
 Tendsto x atTop atTop ∧ Tendsto (fun n=>(x n)^2/ell (p n)) atTop (𝓝 2) := by
 let k:=fun n=>2*p n
 have hk:Tendsto k atTop atTop:=tendsto_atTop_mono (fun n=>show p n≤2*p n by omega) hp
 have q:Tendsto (fun n=>(k n:ℝ)*Q (x n)) atTop (𝓝 2):=by
   apply tendsto_const_nhds.congr'
   filter_upwards [quant] with n hn
   dsimp [k];push_cast;linarith only [hn,show (2:ℝ)*(p n)*Q (x n)=2*((p n:ℝ)*Q (x n)) by ring]
 refine ⟨threshold_diverges k x hk q,?_⟩
 have H:=gaussian_threshold_scale k x hk q
 have l:Tendsto (fun n=>log (p n:ℝ)) atTop atTop:=tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
 have L:Tendsto (fun n=>ell (p n)) atTop atTop:=(tendsto_atTop_add_const_left _ _ l)
 have ratio:Tendsto (fun n=>log (k n:ℝ)/ell (p n)) atTop (𝓝 1):=by
   have h:=(L.inv_tendsto_atTop.const_mul (log 2-1)).const_add 1
   rw [mul_zero,add_zero] at h
   apply h.congr'
   filter_upwards [hp.eventually_gt_atTop 0,L.eventually_gt_atTop 0] with n pp pos
   have pr:(p n:ℝ)≠0:=by exact_mod_cast pp.ne'
   dsimp [k];push_cast
   rw [log_mul (by norm_num) pr]
   field_simp [pos.ne'];unfold ell;ring
 have h:=H.mul ratio
 rw [mul_one] at h
 apply h.congr'
 filter_upwards [hk.eventually_gt_atTop 1] with n pp
 exact div_mul_div_cancel₀ (log_pos (show (1:ℝ)<k n by exact_mod_cast pp)).ne'
end
end SelfNormalized.ExtremeQuantileScale
#print axioms SelfNormalized.ExtremeQuantileScale.scale
