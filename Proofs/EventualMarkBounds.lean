import SubcriticalDimension
namespace SelfNormalized.EventualMarkBounds
open MeasureTheory Filter Real PositiveScalar DeletedGaussianTail FractionalCalibration Student
open scoped Topology
noncomputable section
theorem size (x:ℕ→ℝ) (hx:Tendsto x atTop atTop) (big:Tendsto (fun m:ℕ=>(m:ℝ)/(x m)^4) atTop atTop):
 ∀ᶠ m:ℕ in atTop, 6+16*shapeConstant+200*shapeConstant*(1+(x m)^4)+(x m)^2≤((m+1:ℕ):ℝ) := by
 have hc:0≤shapeConstant:=by unfold shapeConstant;positivity
 filter_upwards [hx.eventually_ge_atTop 1,big.eventually_ge_atTop (8+416*shapeConstant)] with m x1 H
 have xx:1≤(x m)^4:=one_le_pow₀ x1
 have yy:(x m)^2≤(x m)^4:=pow_le_pow_right₀ x1 (by decide)
 have xp:0<(x m)^4:=by linarith
 have h:=(le_div_iff₀ xp).mp H
 push_cast
 nlinarith [mul_nonneg hc (sub_nonneg.mpr xx)]
theorem baseline (x:ℕ→ℝ) (hx:Tendsto x atTop atTop) (big:Tendsto (fun m:ℕ=>(m:ℝ)/(x m)^4) atTop atTop) :
 Tendsto (fun m=>(iidNormal (m+1)).real {g|x m<selfRoot g}/Q (x m)) atTop (𝓝 1) := by
 have bn:Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)/(x m)^4) atTop atTop:=tendsto_atTop_mono
    (fun m=>div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (by positivity)) big
 have h:=MovingGaussianColumn.shifted_tail (fun m:ℕ=>m+1) x 0 hx (tendsto_add_atTop_nat 1) bn
 simp only [neg_zero,exp_zero] at h
 apply h.congr'
 filter_upwards [hx.eventually_gt_atTop 0] with m xp
 congr 2
 ext g
 change 0<x m*(selfRoot g-x m) ↔ x m<selfRoot g
 rw [mul_pos_iff_of_pos_left xp,sub_pos]

theorem retention (r:ℕ→ℝ) (non:∀m,0≤r m) (θ:Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)*r m) atTop (𝓝 0)):
 Tendsto (fun m:ℕ=>(1-r m)^m) atTop (𝓝 1) := by
 have lo:=θ.const_sub 1
 rw [sub_zero] at lo
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _
 · filter_upwards [θ.eventually_lt_const (by norm_num: (0:ℝ)<1)] with m h
   have hr:r m≤((m+1:ℕ):ℝ)*r m:=by push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg m) (non m)]
   have hB:=one_add_mul_le_pow (a:= -r m) (by linarith) m
   rw [←sub_eq_add_neg] at hB
   push_cast at *;nlinarith [non m]
 · filter_upwards [θ.eventually_lt_const (by norm_num: (0:ℝ)<1)] with m h
   have hr:r m≤((m+1:ℕ):ℝ)*r m:=by push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg m) (non m)]
   exact pow_le_one₀ (by linarith) (by linarith [non m])
end
end SelfNormalized.EventualMarkBounds
#print axioms SelfNormalized.EventualMarkBounds.retention
