import NoiseAbsorb
import PopulationBudget

noncomputable section
namespace SelfNormalized.ProjectedSandwich
open Real Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1200000 in
/-- At r0=1 the real signed-density norm has no dimension factor. The factorial of the
physical degree suffices even for very small Gaussian projection probabilities. -/
theorem paid_strip_parameters {A T κ K c P:ℝ} (a1:1≤A) (t1:1≤T)
    (kp:0<κ) (kp':0<K) (cp:0<c) (pp:0<P) :
    ∀ᶠ n:ℝ in atTop,∀ (k m:ℕ) {h D:ℝ},0<k→0≤h→1≤D→
      (k:ℝ)≤A*log n→(m:ℝ)≤A*log n→D≤A*log n→(h+1)^2≤A*sqrt n →
      let a:=c*n/(32*(k:ℝ))
      let v:=sqrt (π/(K⁻¹/2))
      let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/v^k
      let G:=sqrt ((m.factorial:ℝ)*T^2)
      ∃ L H:ℝ,0≤L ∧ G≤exp L ∧ exp (-H)≤F ∧
        L+H+P*D+log (1+2*(4*k:ℝ)+sqrt (4*k))≤a ∧
        2*((κ⁻¹/κ)*((k:ℝ)*(h+1)^2)+(k:ℝ))≤a := by
  let v:=sqrt (π/(K⁻¹/2))
  let C:ℝ:=3+14*A+A*P+κ⁻¹*A+|log v|+2*(κ⁻¹/κ)*A+2
  have cv:0<C:=by dsimp [C];positivity
  have vv:0<v:=by dsimp [v];positivity
  have ir:0<κ⁻¹:=inv_pos.mpr kp
  have irr:0<κ⁻¹/κ:=div_pos ir kp
  have big : 3+14*A+A*P+κ⁻¹*A+|log v|+2*(κ⁻¹/κ)*A+2≤C := by
    exact le_rfl
  have bb:=asymptotic_budget (A:=A) (B:=C) (c:=c/32) (by linarith) cv.le (by positivity)
  have fb0 := factorial_budget a1 (le_refl (1:ℝ)) (show 0<(1:ℝ) by norm_num)
  filter_upwards [bb,tendsto_log_atTop.eventually fb0,(tendsto_log_atTop.eventually_ge_atTop (max 1 T)),eventually_ge_atTop (1:ℝ)] with n bd facb lg nn
  intro k m h D hk h0 d1 ks ms ds hs a v' F G
  let l:=log n
  have l1:1≤l:=(le_max_left _ _).trans lg
  have l0:0≤l:=by linarith
  have n1:1≤sqrt n:=by rw [←sqrt_one];exact sqrt_le_sqrt nn
  have k1:1≤(k:ℝ):=by exact_mod_cast hk
  have kn:0≤(k:ℝ):=Nat.cast_nonneg k
  let U:=l^2
  let S:ℝ:=(k:ℝ)*sqrt n
  have l2:l≤U:=by dsimp [U];nlinarith [mul_nonneg (sub_nonneg.mpr l1) l0]
  have lk:(k:ℝ)≤S:=le_mul_of_one_le_right kn n1
  have S0:0≤S:=by dsimp [S];positivity
  have U0:0≤U:=sq_nonneg l
  let H:=κ⁻¹*((k:ℝ)*(h+1)^2)/2+(k:ℝ)*|log v|
  have hh:(k:ℝ)*(h+1)^2≤A*S:=by dsimp [S];rw [mul_left_comm];gcongr
  have hfloor:exp (-H)≤F:=by
    dsimp only [F];change exp (-H)≤exp _/v^k
    rw [le_div_iff₀ (pow_pos vv k),←exp_log vv,←exp_nat_mul,←exp_add]
    apply exp_le_exp.mpr;dsimp [H];nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (log v)) kn]
  have fb: (m.factorial:ℝ)≤exp U := by
    simpa [U,l] using facb m ms
  have tt:T≤exp U:=((le_max_right _ _).trans lg).trans (l2.trans (by linarith [add_one_le_exp U]))
  have gg:G≤exp (2*U):=by
    dsimp only [G];apply (sqrt_le_iff).mpr;refine ⟨(exp_pos _).le,?_⟩
    rw [←exp_nat_mul];apply (mul_le_mul fb (pow_le_pow_left₀ (by linarith) tt 2) (sq_nonneg T) (exp_pos _).le).trans
    rw [←exp_nat_mul,←exp_add];apply exp_le_exp.mpr;norm_num;nlinarith
  have hU:1≤U:=l1.trans l2
  have hcost:H≤(κ⁻¹*A+|log v|)*S:=by
    dsimp [H];nlinarith only [mul_le_mul_of_nonneg_left hh ir.le,mul_le_mul_of_nonneg_right lk (abs_nonneg (log v)),mul_nonneg ir.le (mul_nonneg (show 0≤A by linarith) S0)]
  have rad:2*((κ⁻¹/κ)*((k:ℝ)*(h+1)^2)+(k:ℝ))≤(2*(κ⁻¹/κ)*A+2)*S:=by
    nlinarith only [mul_le_mul_of_nonneg_left hh irr.le,lk]
  have slog:log (1+2*(4*k:ℝ)+sqrt (4*k))≤14*A*U:=by
    have rr:sqrt (4*(k:ℝ))≤4*k:=by
      have z:1≤4*(k:ℝ):=by linarith only [k1]
      have eq : (sqrt (4*(k:ℝ)))^2 ≤ (4*(k:ℝ))^2 := by
        rw [sq_sqrt (by positivity),pow_two];exact le_mul_of_one_le_right (by positivity) z
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq eq (by positivity))
    have kk:(k:ℝ)≤A*U:= ks.trans (mul_le_mul_of_nonneg_left l2 (by linarith))
    apply (Real.log_le_sub_one_of_pos (by positivity : 0<1+2*(4*k:ℝ)+sqrt (4*k))).trans
    nlinarith only [rr,kk]
  have prec:P*D≤A*P*U:=by nlinarith only [mul_le_mul_of_nonneg_left (ds.trans (mul_le_mul_of_nonneg_left l2 (zero_le_one.trans a1))) pp.le]
  have top:C*(U+S)≤a:=by convert bd k k1 ks using 1 <;> dsimp [a,U,S,l] <;> ring
  have ac0:0≤A := zero_le_one.trans a1
  have q1:0≤κ⁻¹*A:=mul_nonneg ir.le ac0
  have q2:0≤(κ⁻¹/κ)*A:=mul_nonneg irr.le ac0
  have q3:0≤A*P:=mul_nonneg ac0 pp.le
  have b₁:2+14*A+A*P≤C:=by dsimp only [C];nlinarith only [q1,q2,abs_nonneg (log v)]
  have b₂:κ⁻¹*A+|log v|≤C:=by dsimp only [C];nlinarith only [ac0,q3,q2]
  have b₃:2*(κ⁻¹/κ)*A+2≤C:=by dsimp only [C];nlinarith only [ac0,q3,q1,abs_nonneg (log v)]
  refine ⟨2*U,H,mul_nonneg (by norm_num) U0,gg,hfloor,?_,?_⟩
  · apply le_trans _ top
    calc 2*U+H+P*D+log (1+2*(4*k:ℝ)+sqrt (4*k)) ≤
          2*U+(κ⁻¹*A+|log v|)*S+(A*P)*U+14*A*U := by gcongr
         _ = (2+14*A+A*P)*U+(κ⁻¹*A+|log v|)*S := by ring
         _ ≤ C*U+C*S := add_le_add (mul_le_mul_of_nonneg_right b₁ U0) (mul_le_mul_of_nonneg_right b₂ S0)
         _ = C*(U+S) := by ring
  · apply rad.trans
    apply le_trans (mul_le_mul_of_nonneg_right b₃ S0)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left U0) cv.le).trans top
end SelfNormalized.ProjectedSandwich
