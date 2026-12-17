import SelfNormalized.Section818CoreCube
import SelfNormalized.Section818CoreGram
import SelfNormalized.Section818CoreTransfer
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

def midConstant (M c:ℝ) :=
  max (max (2+midBar M+2*M*(uniformOrderConstant/c^2)) (midBar M+1))
    (max 1 (centerBandConstant M 0 c 0))

theorem mid_cap [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (data:dataClass P M κ K)
    (mn:0≤M) (cp:0<c) (cu:c≤1) (ru:rate n p≤1) (x:Rows n p):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let lo:=c*√n/(m*D)
    let mid:=c*√n/(m*√D)
    let a:=m*D
    let r:=m^2*(√D)^3/√n
    (∀j l:Fin p,|blockAverage univ (midPair P a lo j l) x|≤midBar M) →
    (∀j:Fin p,|blockAverage univ (midThird r lo j) x|≤midBar M) →
    (∀j:Fin p,x∉omittedColumn c j→|(∑i,x i j)/(n:ℝ)|≤centerBandConstant M 0 c 0*(√D/√n)) →
    GoodMid P c (midConstant M c) x := by
  intro D m lo mid a r pairs cubes means
  obtain ⟨m1,lp,lm,rp,_,ab,_,_,_,tb⟩:=midScale (n:=n) (p:=p) cp cu ru
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have mp:0<m:=zero_lt_one.trans_le m1
  have ap:0<a:=mul_pos mp dp
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sd:=sqrt_pos.mpr dp
  have sn:=sqrt_pos.mpr np
  have kept (j:Fin p) (ok:x∉omittedColumn c j):
      (∑i,middle n lo mid (x i j))≤1/a:=le_of_not_gt (fun z=>ok (Or.inr (Or.inr z)))
  refine ⟨?_,?_,?_⟩
  · intro j l hj hl
    let f:=fun y:Vec p=>cut lo (y j)*cut lo (y l)
    let V:=midPairVar P lo j l
    let b:=(∑i,f (x i))/(n:ℝ)
    have eq:blockAverage univ (midPair P a lo j l) x = a*(b-V):=by
      change (∑i,a*(f (x i)-V))/(n:ℝ)=_
      rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold b;field_simp
    have bd:=pairs j l
    rw [eq,abs_mul,abs_of_pos ap] at bd
    have obs:|b-V|≤midBar M/a:=(le_div_iff₀ ap).mpr ((mul_comm ..).le.trans bd)
    have pop:|V-∫y,y j*y l ∂(P:Measure (Vec p))|≤2*M*(uniformOrderConstant/c^2)/a:=by
      apply (cut_covariance_bias P data lp j l).trans
      apply (le_div_iff₀ ap).mpr
      exact (show 2*M/lo^2*a=2*M*(a/lo^2) by ring).le.trans
        (mul_le_mul_of_nonneg_left ab (by positivity))
    have st:=mid_transfer_product lm (fun i=>x i j) (fun i=>x i l) (kept j hj) (kept l hl)
    refine (abs_sub_le _ b _).trans ((add_le_add st
      ((abs_sub_le b V _).trans (add_le_add obs pop))).trans ?_)
    rw [←add_div,←add_div,←add_div]
    refine div_le_div_of_nonneg_right ?_ ap.le
    exact (show 1+1+(midBar M+2*M*(uniformOrderConstant/c^2)) =
      2+midBar M+2*M*(uniformOrderConstant/c^2) by ring).le.trans
      ((le_max_left ..).trans (le_max_left ..))
  · intro j hj
    let S:=m^2*(√D)^3
    have sp:0<S:=by unfold S;positivity
    have id:S*(∑i,|cut lo (x i j)/√n|^3)=blockAverage univ (midThird r lo j) x:=by
      unfold blockAverage midThird r
      rw [mul_sum,sum_div]
      apply sum_congr rfl;intro i _
      rw [abs_div,abs_of_pos sn,div_pow,show (√(n:ℝ))^3=(√(n:ℝ))^2*√n by ring,sq_sqrt np.le]
      unfold S;ring
    have first: (∑i,|cut lo (x i j)/√n|^3)≤midBar M/S:=by
      rw [le_div_iff₀ sp,mul_comm,id];exact (le_abs_self _).trans (cubes j)
    apply (mid_transfer_cube lp lm (fun i=>x i j) (kept j hj)).trans
    rw [←div_eq_mul_one_div]
    apply (add_le_add first tb).trans
    rw [←add_div]
    exact div_le_div_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) sp.le
  · intro j hj
    rw [mul_div_assoc]
    exact (means j hj).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (by positivity))

end OrdinaryWildThreeHalves.EvenFit
