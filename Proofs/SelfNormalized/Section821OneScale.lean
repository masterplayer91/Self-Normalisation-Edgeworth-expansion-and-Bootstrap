import SelfNormalized.Section821OneRow

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

theorem cubic_design [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (R:Table k)
    (diag:∀j,R j j=1) (hk:1≤k) {r:ℝ} (rp:0≤r):
    r^3*(∑i,size (centeredDesign J x i)^3) ≤
    2*(1+k)*(1+width (1*(1+k)*r) R J x):=by
  let d:=1*(1+k)*r
  let W:=width d R J x
  have wn:0≤W:=width_nn ..
  have bn:=block_nn J x
  have a:=total_nn (raw J x-R)
  have b:=mul_nonneg (div_nonneg (fourth_nn k d) (Nat.cast_nonneg n)) bn
  have c:=mul_nonneg (show 0≤16*d^2 by positivity) (e_non (av J x))
  have z:total (raw J x-R)≤W:=by
    unfold W width
    linarith only [a,b,c,mul_nonneg (show 0≤d^4 by positivity) a]
  have g(j:Fin k): (∑i,x i (J j)^2)/(n:ℝ) ≤ 2+W:=by
    have h:= (entry (raw J x - R) j j).trans (sqrt_le_sqrt z)
    simp only [Pi.sub_apply,diag,raw,←sq] at h
    linarith only [(abs_le.mp h).2,sq_nonneg (1-√W),sq_sqrt wn,wn]
  have h₂:=(design_second J x).trans (sum_le_sum (s:=univ) fun j _=>g j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  have kn:1≤(k:ℝ):=by exact_mod_cast hk
  have k1:1≤EvenFit.K:=by linarith [EvenFit.Kpos]
  have knn:=zero_le_one.trans k1
  have dn:r≤d:=le_mul_of_one_le_left rp (by simp)
  have f:r^6*16*k ≤ fourthCoef k d:=by
    have p:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) k1)
      (show 1≤2*(k:ℝ) by linarith)
    have m:d^2≤EvenFit.K+EvenFit.K^2*(d^2*(2*k)):=by
      linarith only [knn,mul_le_mul_of_nonneg_left p (sq_nonneg d)]
    unfold fourthCoef
    have l:=pow_le_pow_left₀ rp dn 6
    have u:=mul_le_mul_of_nonneg_right m (show 0≤d^4 by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (l.trans ((show d^6=d^2*d^4 by ring).le.trans u)) (by norm_num)) (Nat.cast_nonneg _)
  have h₄:r^6*(∑i,size (centeredDesign J x i)^4)≤ W:=by
    refine (mul_le_mul_of_nonneg_left (design_fourth J x) (by positivity)).trans ?_
    rw [show r^6*(16*k*blockFourth J x/n)=r^6*16*k/n*blockFourth J x by ring]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right f (Nat.cast_nonneg _)) bn).trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity:0≤2+16*d^4) a)).trans (le_add_of_nonneg_right c)
  have row(v:ℝ):r^3*v^3 ≤ v^2 + r^6*v^4:=by
    linarith only [sq_nonneg (v-r^3*v^2),sq_nonneg v,sq_nonneg (r^3*v^2)]
  have l:=sum_le_sum (s:=univ) fun i _=>row (size (centeredDesign J x i))
  rw [←mul_sum,sum_add_distrib,←mul_sum] at l
  refine l.trans ((add_le_add h₂ h₄).trans ?_)
  change _ ≤ 2*(1+k)*(1+W);linarith only [wn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) wn]

def skewConst (L H V:ℝ):=2*hermCost 1 H L * (1+|V|)^3

theorem herm_scale {H V r:ℝ} (hn:0≤H) (ln:0≤L) (k:ℕ)
    (r1:1≤r) (tu:|t|≤V*r):
    hermCost (1+|t|) ((1+|t|)*(1+k)*H) L * (1+k)^3 * (2*(1+k)) ≤
    exp 7^k * skewConst L H V * r^3:=by
  let m:=1+(k:ℝ)
  let q:=1+|t|
  let a:=q*m
  have mp:1≤m:=by unfold m;simp
  have qp:1≤q:=le_add_of_nonneg_right (abs_nonneg t)
  have ap:1≤a:=one_le_mul_of_one_le_of_one_le qp mp
  have a2:=one_le_pow₀ (n:=2) ap
  have a3:=one_le_pow₀ (n:=3) ap
  have a23:=pow_le_pow_right₀ ap (by decide:2≤3)
  have qa:q≤a:=le_mul_of_one_le_right (by linarith) mp
  have j:hermCost q (a*H) L ≤ hermCost 1 H L * a^3:=by
    unfold hermCost
    have l:=mul_le_mul_of_nonneg_right qa (by positivity:0≤2*(4*(a*H)^2+32)+L)
    linarith only [l,a3,mul_le_mul_of_nonneg_left a3 ln,mul_le_mul_of_nonneg_left
      a23 (by positivity:0≤L*H^2),ap.trans (le_self_pow₀ ap (by decide:3≠0)),
      le_self_pow₀ ap (by decide:3≠0),mul_le_mul_of_nonneg_left
      (le_self_pow₀ ap (by decide:3≠0)) ln]
  have m7:m^7≤exp 7^k:=by
    have z:m≤exp k:=by unfold m;rw [add_comm];exact add_one_le_exp _
    refine (pow_le_pow_left₀ (zero_le_one.trans mp) z 7).trans_eq ?_
    rw [←exp_nat_mul,←exp_nat_mul];norm_num [mul_comm]
  have q3:q^3≤((1+|V|)*r)^3:=by
    refine pow_le_pow_left₀ (by linarith) ?_ _
    unfold q;linarith only [tu,r1,mul_le_mul_of_nonneg_right (le_abs_self V) (zero_le_one.trans r1)]
  have hn':0≤hermCost 1 H L:=by unfold hermCost;positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j (by positivity:0≤(1+(k:ℝ))^3))
    (by positivity:0≤2*(1+(k:ℝ)))).trans ?_
  have e:=mul_le_mul m7 q3 (by positivity) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left e (show 0≤2*hermCost 1 H L by positivity)).trans_eq ?_)
  · unfold a m;exact le_of_eq (by ring)
  · unfold skewConst;ring

end OrdinaryWildThreeHalves.EvenFit.One
