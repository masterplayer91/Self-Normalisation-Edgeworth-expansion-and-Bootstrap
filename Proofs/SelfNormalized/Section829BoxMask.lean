import SelfNormalized.Section829BoxDecay
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}

theorem box_mask_bound {w f:ℂ} {u M:ℝ} (mn:0≤M) (wb:‖w‖≤1)
    (ub:u∈Icc (0:ℝ) 1) (fb:u≠0→‖f‖≤M):
    ‖(u:ℂ)*w*f‖≤M:=by
  by_cases u0:u=0
  · simpa [u0] using mn
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ub.1]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right ub.1 wb).trans ub.2)).trans (fb u0)

theorem box_mask_move {w f g:ℂ} {u v A F M d:ℝ}
    (an:0≤A) (fn:0≤F) (mn:0≤M) (dn:0≤d)
    (wb:‖w‖≤1) (ub:u∈Icc (0:ℝ) 1) (vb:v∈Icc (0:ℝ) 1)
    (uv:|u-v|≤A*d)
    (fb:u≠0→‖f‖≤M) (gb:v≠0→‖g‖≤M)
    (fg:u≠0→v≠0→‖f-g‖≤M*((1+F)*d)):
    ‖(u:ℂ)*w*f-(v:ℂ)*w*g‖≤M*(1+A+F)*d:=by
  have less:A*d*M≤M*(1+A+F)*d:=by
    linarith only [mul_nonneg mn dn,mul_nonneg (mul_nonneg mn fn) dn]
  have wd:‖((u:ℂ)-(v:ℂ))*w‖≤A*d:=by
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) wb).trans uv
  by_cases hu:u=0
  · by_cases hv:v=0
    · simp only [hu,hv,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
      positivity
    rw [show (u:ℂ)*w*f-(v:ℂ)*w*g=((u:ℂ)-(v:ℂ))*w*g by simp [hu],norm_mul]
    exact (mul_le_mul wd (gb hv) (norm_nonneg _) (by positivity)).trans less
  by_cases hv:v=0
  · rw [show (u:ℂ)*w*f-(v:ℂ)*w*g=((u:ℂ)-(v:ℂ))*w*f by simp [hv],norm_mul]
    exact (mul_le_mul wd (fb hu) (norm_nonneg _) (by positivity)).trans less
  rw [show (u:ℂ)*w*f-(v:ℂ)*w*g=((u:ℂ)-(v:ℂ))*w*f+(v:ℂ)*w*(f-g) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul wd (fb hu) (norm_nonneg _) (by positivity))
    (box_mask_bound (by positivity) wb vb (fun _=>fg hu hv))).trans_eq (by ring)

end SelfNormalized.TwoRunBounds.Pop
end
