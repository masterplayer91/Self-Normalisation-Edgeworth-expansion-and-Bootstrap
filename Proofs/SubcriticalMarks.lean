import FractionalCalibration
namespace SelfNormalized.SubcriticalMarks
open Filter Real FractionalCalibration
open scoped Topology
noncomputable section
theorem identity {m:ℕ} (hm:0<m) (x q:ℝ):
 (m:ℝ)*intensity q x m = ((x^6)/(m:ℝ))^(q/6)*(m:ℝ)^(1-q/3)/2 := by
 have mp:0<(m:ℝ):=by exact_mod_cast hm
 unfold intensity
 rw [div_rpow (sq_nonneg _) mp.le,div_rpow (by positivity) mp.le]
 have xx:(x^6)^(q/6)=(x^2)^(q/2):=by
   rw [show x^6=(x^2)^3 by ring,←rpow_natCast (x^2),←rpow_mul (sq_nonneg x)]
   congr 1;push_cast;ring
 rw [xx]
 have mm:(m:ℝ)^(1-q/3)*(m:ℝ)^(q/2)=(m:ℝ)*(m:ℝ)^(q/6):=by
   rw [←rpow_add mp]
   conv_rhs=>lhs;rw [←rpow_one (m:ℝ)]
   rw [←rpow_add mp];congr 1;ring
 field_simp [ne_of_gt (rpow_pos_of_pos mp (q/2)),ne_of_gt (rpow_pos_of_pos mp (q/6))]
 rw [show (3-q)/3=1-q/3 by ring] <;> first | linear_combination -2*((x^2)^(q/2))*mm | ring

theorem vanishing (x:ℕ→ℝ) {q:ℝ} (hq:3<q) (small:Tendsto (fun m:ℕ=>(x m)^6/(m:ℝ)) atTop (𝓝 0)):
 Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)*intensity q (x m) m) atTop (𝓝 0) := by
 have a:=small.rpow_const (p:=q/6) (Or.inr (by linarith))
 rw [zero_rpow (by linarith :q/6≠0)] at a
 have b:Tendsto (fun m:ℕ=>(m:ℝ)^(1-q/3)) atTop (𝓝 0):=
   by
    rw [show 1-q/3 = -(q/3-1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith:0<q/3-1)).comp tendsto_natCast_atTop_atTop
 have c:=(a.mul b).div_const 2
 rw [mul_zero,zero_div] at c
 have fac:Tendsto (fun m:ℕ=>1+(m:ℝ)⁻¹) atTop (𝓝 1):=by simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1
 have H:=fac.mul c
 rw [one_mul] at H
 apply H.congr'
 filter_upwards [eventually_gt_atTop 0] with m hm
 rw [←identity hm]
 have mp:0<(m:ℝ):=by exact_mod_cast hm
 push_cast;field_simp [mp.ne'];ring
end
end SelfNormalized.SubcriticalMarks
#print axioms SelfNormalized.SubcriticalMarks.vanishing
