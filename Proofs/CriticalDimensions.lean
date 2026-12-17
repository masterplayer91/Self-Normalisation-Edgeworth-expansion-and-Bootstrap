import BetaThreshold
namespace SelfNormalized.CriticalDimensions
open Filter Real Specification
open scoped Topology
noncomputable section
def p (t:ℕ):ℕ:=2^t
def N (k t:ℕ):ℕ:=(k*t)^3
def c (k:ℕ):ℝ:=log 2/k
def w (k:ℕ):ℝ:=(c k)^(3/2:ℝ)
theorem cp {k:ℕ}(hk:0<k):0<c k:=div_pos (log_pos (by norm_num)) (by exact_mod_cast hk)
theorem wp {k:ℕ}(hk:0<k):0<w k:=rpow_pos_of_pos (cp hk) _
theorem p_inf:Tendsto p atTop atTop:=Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
theorem n_mono {k:ℕ}(hk:0<k):StrictMono (N k):=by
 intro a b ab;unfold N;gcongr
theorem l (t:ℕ):log (p t:ℝ)=t*log 2:=by simp [p,log_pow]
theorem root (k t:ℕ)(z:ℝ):((N k t:ℕ):ℝ)^z=((k:ℝ)*t)^(3*z):=by
 unfold N;push_cast;rw [←rpow_natCast _ 3,←rpow_mul (by positivity)];norm_num
theorem ratio {k:ℕ}(hk:0<k):Tendsto (fun t=>log (p t:ℝ)/((N k t:ℕ):ℝ)^(1/3:ℝ)) atTop (𝓝 (c k)):=by
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_gt_atTop 0] with t ht
 rw [root,l];norm_num;unfold c
 have t0:(t:ℝ)≠0:=by exact_mod_cast ht.ne'
 field_simp <;> ring
theorem scale {k:ℕ}(hk:0<k):Tendsto (fun t=>wScale (N k t) (p t)) atTop (𝓝 (w k)):=by
 have inv:=(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
 have h:=(inv.add_const (log 2)).div_const (k:ℝ)
 rw [zero_add] at h
 apply (h.rpow_const (Or.inr (by norm_num:0≤(3/2:ℝ)))).congr'
 filter_upwards [eventually_gt_atTop 0] with t ht
 have tp:0<(t:ℝ):=by exact_mod_cast ht
 have kp:0<(k:ℝ):=by exact_mod_cast hk
 have a:((t:ℝ)⁻¹+log 2)/k=(ell (p t))/((k:ℝ)*t):=by unfold ell;rw [l];field_simp;ring
 change (((t:ℝ)⁻¹+log 2)/k)^(3/2:ℝ)=_
 rw [a,div_rpow (by unfold ell;rw [l];positivity) (by positivity)]
 unfold wScale;rw [sqrt_eq_rpow,root];norm_num
theorem small:Tendsto w atTop (𝓝 0):=by
 have h:=(tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
 simpa [w,c,zero_rpow (by norm_num:(3/2:ℝ)≠0)] using h.rpow_const (Or.inr (by norm_num:0≤(3/2:ℝ)))
end
end SelfNormalized.CriticalDimensions
