import ExtremeQuantileScale
namespace SelfNormalized.FractionalCalibration
open Filter Real DeletedGaussianTail Specification
open scoped Topology
noncomputable section
def intensity (q x:ℝ) (m:ℕ):ℝ := (x^2/(m:ℝ))^(q/2)/2

theorem budget {m:ℕ} (hm:0<m) {x:ℝ} (hx:0<x) (q:ℝ):
 intensity q x m*|sqrt (m:ℝ)/x|^q=1/2 := by
 have h:(0:ℝ)<m:=by exact_mod_cast hm
 rw [abs_of_pos (div_pos (sqrt_pos.mpr h) hx),show q=2*(q/2) by ring]
 unfold intensity
 rw [show 2*(q/2)/2=q/2 by ring,rpow_mul (div_nonneg (sqrt_nonneg _) hx.le),rpow_two,
   div_pow,sq_sqrt h.le]
 rw [div_mul_eq_mul_div,←mul_rpow (by positivity) (by positivity)]
 rw [show (x^2/(m:ℝ))*((m:ℝ)/x^2)=1 by field_simp,one_rpow]

theorem ratio {m p:ℕ} (hm:0<m) (hp:0<p) (x q:ℝ):
 ((m+1:ℕ):ℝ)*intensity q x m / tailScale (m+1) p q =
 (((m+1:ℕ):ℝ)/(m:ℝ))^(q/2)*(x^2/ell p)^(q/2)/2 := by
 have mp:0<(m:ℝ):=by exact_mod_cast hm
 have np:0<((m+1:ℕ):ℝ):=by positivity
 have lp:0<ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
 unfold intensity tailScale
 rw [div_rpow (sq_nonneg _) mp.le,div_rpow np.le mp.le,div_rpow (sq_nonneg _) lp.le]
 have comb:((m+1:ℕ):ℝ)*((m+1:ℕ):ℝ)^((q-2)/2)=((m+1:ℕ):ℝ)^(q/2):=by
   conv_lhs => lhs;rw [←rpow_one (((m+1:ℕ):ℝ))]
   rw [←rpow_add np];congr 1;ring
 field_simp [ne_of_gt (rpow_pos_of_pos mp (q/2)),ne_of_gt (rpow_pos_of_pos lp (q/2)),ne_of_gt (rpow_pos_of_pos np ((q-2)/2))]
 push_cast at comb
 rw [←comb];ring

theorem calibrated (p:ℕ→ℕ) (x:ℕ→ℝ) (q:ℝ) (hp:Tendsto p atTop atTop)
 (quant:∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=1) :
 Tendsto (fun m=>((m+1:ℕ):ℝ)*intensity q (x m) m/tailScale (m+1) (p m) q) atTop (𝓝 (2^(q/2)/2)) := by
 have h:=(ExtremeQuantileScale.scale p x hp quant).2
 have one:Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)/(m:ℝ)) atTop (𝓝 1):=by
   have inv:=(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
   have u:=inv.const_add 1
   rw [add_zero] at u
   apply u.congr'
   filter_upwards [eventually_gt_atTop 0] with m hm
   have mr:0<(m:ℝ):=by exact_mod_cast hm
   push_cast;field_simp [mr.ne']
 have prod:=(one.rpow_const (p:=q/2) (Or.inl one_ne_zero)).mul (h.rpow_const (p:=q/2) (Or.inl (by norm_num)))
 have v:=prod.div_const 2
 simp only [one_rpow,one_mul] at v
 apply v.congr'
 filter_upwards [eventually_gt_atTop 0,hp.eventually_gt_atTop 0] with m hm pp
 exact (ratio hm pp (x m) q).symm
end
end SelfNormalized.FractionalCalibration
#print axioms SelfNormalized.FractionalCalibration.calibrated
