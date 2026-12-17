import SelfNormalized.Section820MidDef

/-! Deterministic comparison of the original and raw-product screens. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

theorem hit_scaled {x z a b B:ℝ} (bn:0≤B) (ab:B*a≤b) (zx:|z|≤B*|x|) :
    hit b z ≤ hit a x := by
  unfold hit
  split_ifs with h g
  · exact le_rfl
  · exact False.elim ((not_lt.mpr (zx.trans ((mul_le_mul_of_nonneg_left (le_of_not_gt g) bn).trans ab))) h)
  · norm_num
  · exact le_rfl

theorem middle_scaled (n:ℕ) {x z a m l S B:ℝ}
    (bn:0≤B) (ab:B*a≤l) (zx:|z|≤B*|x|) (sp:0≤S) :
    middle n l S z ≤ B^2*middle n a m x + S^2/n*hit m x := by
  have g : 0≤hit m x := by unfold hit;split <;> norm_num
  unfold middle
  split_ifs with hz hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((sq_le_sq.mpr (zx.trans_eq (by rw [abs_mul,abs_of_nonneg bn] : B*|x| = |B*x|))).trans_eq (mul_pow ..))
      (Nat.cast_nonneg _)
  · have ax : a< |x| := lt_of_not_ge fun h=>not_lt.mpr
      (zx.trans ((mul_le_mul_of_nonneg_left h bn).trans ab)) hz.1
    have h : m< |x| := lt_of_not_ge fun h=>hx ⟨ax,h⟩
    rw [hit,if_pos h,mul_one,mul_zero,zero_add]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hz.2.trans_eq (abs_of_nonneg sp).symm))
      (Nat.cast_nonneg _)
  all_goals positivity

theorem gate_raw {x z:Vec n} {l₀ m₀ h₀ l m h a:ℝ} (bn:0≤B)
    (ll:B*l₀≤l) (mm:B*m₀≤m) (hh:B*h₀≤h)
    (mp:0≤m) (sm:m^2/n≤a) (bd:∀i,|z i|≤B*|x i|)
    (ok:¬omitted x l₀ m₀ h₀ a):
    ¬omitted z l m h ((B^2+2)*a) := by
  have nh:(∑i,hit h₀ (x i))<1:=lt_of_not_ge fun e=>ok (Or.inl e)
  have nm:(∑i,hit m₀ (x i))<2:=lt_of_not_ge fun e=>ok (Or.inr (Or.inl e))
  have ne:(∑i,middle n l₀ m₀ (x i))≤a:=le_of_not_gt fun e=>ok (Or.inr (Or.inr e))
  rintro (u|v|r)
  · exact not_le.mpr nh (u.trans (sum_le_sum fun i _=>hit_scaled bn hh (bd i)))
  · exact not_le.mpr nm (v.trans (sum_le_sum fun i _=>hit_scaled bn mm (bd i)))
  · have h:=(sum_le_sum (s:=univ) fun i _=>middle_scaled (m:=m₀) n bn ll (bd i) mp)
    rw [sum_add_distrib,←mul_sum,←mul_sum] at h
    refine not_lt.mpr (h.trans ?_) r
    linarith only [mul_le_mul_of_nonneg_left ne (sq_nonneg B),sm,
      mul_le_mul_of_nonneg_left nm.le (show 0≤m^2/n by positivity)]

theorem both_scale [NeZero n] [NeZero p] (bp:0<b) (bu:b≤1) (bp₀:0<b₀)
    (_bn:0≤B) (gap:b₀*(B+1)≤b/4) (ru:rate n p≤1):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let lo:=fun c:ℝ=>c*√n/(m*D)
    let mid:=fun c:ℝ=>c*√n/(m*√D)
    let top:=fun c:ℝ=>c*√n/√D
    B*lo b₀≤lo b ∧ B*mid b₀≤mid b/2 ∧ B*top b₀≤top b ∧
    0<mid b ∧ (mid b)^2/n ≤ 1/(m*D) ∧ (mid b/√n)^3 ≤ 1/(m^2*(√D)^3) := by
  intro D m lo mid top
  have d1:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le d1
  have sp:=sqrt_pos.mpr dp
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  have m1:1≤m:=(retained_scale_arithmetic (n:=n) (p:=p) bp bu ru).1
  have mp:=zero_lt_one.trans_le m1
  have sb:B*b₀≤b/2:=by linarith
  have ub:B*b₀≤b:=by linarith
  refine ⟨?_,?_,?_,by unfold mid;positivity,?_,?_⟩
  · unfold lo; rw [←mul_div_assoc,←mul_assoc];gcongr
  · unfold mid
    refine le_trans ?_ (show b/2*√n/(m*√D) = b*√n/(m*√D)/2 by ring).le
    rw [←mul_div_assoc,←mul_assoc];gcongr
  · unfold top; rw [←mul_div_assoc,←mul_assoc];gcongr
  · calc
      _ = b^2/m * (1/(m*D)) := by
        unfold mid;rw [div_pow,mul_pow,mul_pow,sq_sqrt np.le,sq_sqrt dp.le];field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one mp).mpr
        ((pow_le_one₀ bp.le bu).trans m1))
  · calc
      _ = b^3/m * (1/(m^2*(√D)^3)) := by unfold mid;field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one mp).mpr
        ((pow_le_one₀ bp.le bu).trans m1))

theorem raw_retained [NeZero n] [NeZero p] (bp:0<b) (bu:b≤1) (bp₀:0<b₀)
    (bn:0≤B) (gap:b₀*(B+1)≤b/4) (ru:rate n p≤1)
    (x z:Rows n p) (bd:∀i j,|z i j|≤B*|x i j|) (j:Fin p) (ok:x∉omittedColumn b₀ j):
    z∉looseOmitted b (B^2+2) j:=by
  obtain ⟨ll,mm,hh,mp,sm,_⟩:=both_scale (n:=n) (p:=p) bp bu bp₀ bn gap ru
  have a:=gate_raw bn ll (mm.trans (half_le_self mp.le)) hh mp.le sm (fun i=>bd i j) ok
  rw [←div_eq_mul_one_div] at a
  exact a

end OrdinaryWildThreeHalves.EvenFit.One
end
