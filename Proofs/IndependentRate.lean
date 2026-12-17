import IndependentScales
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification RowCoefficient Real Filter
open scoped BigOperators Topology

set_option maxHeartbeats 900000 in
theorem uniformSmallBudget {q K c:ℝ}(q2:2<q)(q4:q≤4)(K0:0≤K)(c0:0<c):
    ∃ C d:ℝ,0<C ∧ 0<d ∧ ∀ᶠ n:ℕ in atTop,∀(p:ℕ)(z:ℝ),0<p→0≤z→z≤1→
     errorScale q z n p≤d→
    let H:=height n p
    let u:=K*rowU q n
    let v:=K*rowV z n
    let w:=K*rowW z n
    let F:=remoteFloor w H
    let a:=intervalBudget p (logBudget p q u v w) F
    let b:=intervalBudget p (logBudget p q u v 0) F
    rowBudget q u v w H≤min c 1 ∧ a≤1/2 ∧ 16*exp 2*(b+a^2)≤C*errorScale q z n p:=by
  let S:=exp 36*K
  let V:=2+K*exp 9
  let D:=1+5^6*K+2*(S+V)
  have S0:0≤S:=mul_nonneg (exp_pos _).le K0
  have V0:0≤V:=by dsimp [V];positivity
  have D1:1≤D:=by dsimp only [D];nlinarith
  let l:=min (min c 1) (1/2)
  have lp:0<l:=lt_min (lt_min c0 (by norm_num)) (by norm_num)
  let r:=l/(4*D)
  have rp:0<r:=div_pos lp (by linarith)
  have l1:l≤1/2:=min_le_right ..
  have lc:l≤min c 1:=min_le_left ..
  have rD:r*(4*D)=l:=div_mul_cancel₀ _ (by linarith)
  have r1:r≤1:=by nlinarith [mul_nonneg rp.le (sub_nonneg.mpr D1)]
  let C:=16*exp 2*(D+4*D^2)
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,r^2,cp,pow_pos rp _,?_⟩
  have htr:=(transient q2).eventually (gt_mem_nhds rp)
  filter_upwards [htr,eventually_ge_atTop 1] with n hn hn1 p z hp z0 z1 hR
  dsimp only
  let R:=errorScale q z n p
  let Z:=z*wScale n p
  have nn:0<n:=hn1
  have el:0≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have u0:0≤tailScale n p q:=by unfold tailScale;positivity
  have Z0:0≤Z:=by unfold Z wScale;positivity
  have R0:0≤R:=by dsimp [R,errorScale];positivity
  have tR:tailScale n p q≤R:=le_add_of_nonneg_right (sq_nonneg _)
  have Zr:Z≤r:=by
    have hz:Z^2≤R:=le_add_of_nonneg_left u0
    by_contra c;have gg:=pow_lt_pow_left₀ (lt_of_not_ge c) rp.le (by decide : (2:ℕ)≠0)
    exact (not_lt_of_ge (hz.trans hR)) gg
  have Rr:R≤r:=hR.trans (by nlinarith [mul_nonneg rp.le (sub_nonneg.mpr r1)])
  have Rt:R≤1:=Rr.trans r1
  let F:=remoteFloor (K*rowW z n) (height n p)
  let a:=intervalBudget p (logBudget p q (K*rowU q n) (K*rowV z n) (K*rowW z n)) F
  let b:=intervalBudget p (logBudget p q (K*rowU q n) (K*rowV z n) 0) F
  have pF:(p:ℝ)*F≤V*R:=(remoteWeights nn hp q2.le q4 z0 z1 K0).trans (mul_le_mul_of_nonneg_left tR V0)
  have ea:=scaleAlgebra (n:=n) hp q z K
  have aLE:a≤D*(R+Z):=by
    dsimp only [a,intervalBudget];rw [ea.1]
    change 2*(S*(R+Z)+(p:ℝ)*F)≤D*(R+Z)
    dsimp only [D]; nlinarith [mul_nonneg V0 Z0,mul_nonneg K0 (add_nonneg R0 Z0)]
  have bLE:b≤D*R:=by
    dsimp only [b,intervalBudget];rw [ea.2]
    change 2*(S*R+(p:ℝ)*F)≤D*R
    dsimp only [D];nlinarith [mul_nonneg K0 R0]
  have a0:0≤a:=by
    dsimp only [a,intervalBudget];rw [ea.1]
    have hf:0≤F:=by dsimp [F,remoteFloor,rowW];positivity
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg S0 (add_nonneg R0 Z0)) (mul_nonneg (Nat.cast_nonneg _) hf))
  have heightLE:=heightBudget nn hp (by linarith : 0≤q) (by linarith : q≤6) z0 z1 K0
  have hR1: rowBudget q (K*rowU q n) (K*rowV z n) (K*rowW z n) (height n p)≤l:=by
    apply heightLE.trans
    calc _≤(5:ℝ)^6*K*(r+r+r):=by apply mul_le_mul_of_nonneg_left _ (by positivity);exact add_le_add (add_le_add Rr Zr) hn.le
         _≤4*D*r:=by
           have d5:(5:ℝ)^6*K≤D:=by dsimp only [D];linarith only [S0,V0]
           nlinarith only [mul_le_mul_of_nonneg_right d5 rp.le,mul_nonneg (show 0≤D by linarith only [D1]) rp.le]
         _=l:=by linarith only [rD]
  have a1:a≤1/2:=by
    apply aLE.trans
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add Rr Zr) (by linarith : 0≤D))
    calc D*(r+r)=l/2:=by linear_combination rD/2
         _≤1/2:=by linarith only [l1]
  have sq:(R+Z)^2≤4*R:=by
    have zz:Z^2≤R:=le_add_of_nonneg_left u0
    nlinarith [sq_nonneg (R-Z),mul_nonneg R0 (sub_nonneg.mpr Rt)]
  have A:=pow_le_pow_left₀ a0 aLE 2
  rw [mul_pow] at A
  have A':a^2≤4*D^2*R:=A.trans ((mul_le_mul_of_nonneg_left sq (sq_nonneg _)).trans_eq (by ring))
  refine ⟨hR1.trans lc,a1,?_⟩
  change 16*exp 2*(b+a^2)≤C*R
  apply (mul_le_mul_of_nonneg_left (add_le_add bLE A') (show 0≤16*exp 2 by positivity)).trans_eq
  unfold C;ring

end SelfNormalized.IndependentExpansion
