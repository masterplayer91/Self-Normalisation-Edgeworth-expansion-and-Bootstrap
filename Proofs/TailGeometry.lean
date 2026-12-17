import ClippedTail
open Real Filter
noncomputable section
namespace SelfNormalized.PhysicalTail
/-- Under t ≤ H sqrt(L+D) every scalar tilt budget holds at all sufficiently large D
uniformly in the original n and in each retained sample size m ≥ n/2. -/
theorem scalar_geometry {n m L D H t:ℝ} (np:0<n) (mp:0<m) (half:n≤2*m) (L1:1≤L) (D1:1≤D)
    (H0:0≤H) (dom:4*H^2≤D) (tp:0≤t) (tr:t≤H*sqrt (L+D)) :
    let h:=(sqrt m)⁻¹
    let X:=sqrt L/sqrt n
    let τ:=(D*X)⁻¹
    τ*h*|t|≤1 ∧ |h*t|≤2*D^(3/2:ℝ)*X ∧
    ∀u∈({0,t^2,-t^2}:Set ℝ),|-(h^2)*t*t/2+u*h^2|≤2*D^(5/2:ℝ)*X^2 := by
  intro h X τ
  have Lp:0<L:=by linarith
  have Dp:0<D:=by linarith
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr mp)
  have Xp:0<X:=div_pos (sqrt_pos.mpr Lp) (sqrt_pos.mpr np)
  have Ld : L+D≤2*L*D := by nlinarith [mul_nonneg (show 0≤L-1 by linarith) (show 0≤D-1 by linarith)]
  have sqr := pow_le_pow_left₀ tp tr 2
  rw [mul_pow,sq_sqrt (by linarith)] at sqr
  have sqr' := sqr.trans (mul_le_mul_of_nonneg_left Ld (sq_nonneg H))
  have eq : (h*t)^2=t^2/m := by dsimp only [h];rw [mul_pow,inv_pow,sq_sqrt mp.le];ring
  have eq2 : (D*X)^2=D^2*L/n := by dsimp only [X];rw [mul_pow,div_pow,sq_sqrt Lp.le,sq_sqrt np.le];ring
  have num:(h*t)^2≤(D*X)^2 := by
    rw [eq,eq2,div_le_div_iff₀ mp np]
    calc _ ≤ (H^2*(2*L*D))*(2*m) := mul_le_mul sqr' half np.le (by positivity)
         _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr dom) (mul_nonneg (mul_nonneg Dp.le Lp.le) mp.le)]
  have ht:h*t≤D*X := (sq_le_sq₀ (mul_nonneg hp.le tp) (mul_nonneg Dp.le Xp.le)).mp num
  have d15 : D≤D^(3/2:ℝ):= by convert Real.rpow_le_rpow_of_exponent_le D1 (by norm_num : (1:ℝ)≤3/2) using 1;rw [rpow_one]
  have d25 : D^2≤D^(5/2:ℝ):= by convert Real.rpow_le_rpow_of_exponent_le D1 (by norm_num : (2:ℝ)≤5/2) using 1;norm_cast
  constructor
  · dsimp [τ];rw [abs_of_nonneg tp,mul_assoc,←div_eq_inv_mul,div_le_one (mul_pos Dp Xp)];exact ht
  constructor
  · rw [abs_of_nonneg (mul_nonneg hp.le tp)];apply ht.trans
    nlinarith [mul_le_mul_of_nonneg_right d15 Xp.le]
  intro u hu
  have absu:|u|≤t^2 := by rcases hu with hu|hu|hu;all_goals change u=_ at hu;subst u;simp [abs_of_nonneg (sq_nonneg t),sq_nonneg]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg h),abs_of_nonneg tp,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg (sq_nonneg h)]
  have ss:=mul_le_mul_of_nonneg_right absu (sq_nonneg h)
  have dd:=mul_le_mul_of_nonneg_right d25 (sq_nonneg X)
  nlinarith only [ss,num,dd,sq_nonneg (D*X)]
end SelfNormalized.PhysicalTail
end
