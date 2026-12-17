import SelfNormalized.Section820MidDef

/-! The middle truncation argument with a fixed multiple H in the
deletion threshold. This adjustment is used only for the uncentered rows. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

theorem loose_center_cap {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) {M κ K c:ℝ}
    (data:dataClass P M κ K) (cp:0<c) (cu:c≤1) (ru:rate n p≤1):
    let D:=logSize n p;let q:=sqrt D/sqrt n
    let V:=centerBandConstant M 0 c 0
    (sample P n).real {x|∃j:Fin p,x∉looseOmitted c H j ∧ V*q < |(∑i,x i j)/(n:ℝ)|}≤2*p*exp (-3*D):=by
  intro D q V
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*sqrt n/(m*sqrt D);let top:=c*sqrt n/sqrt D
  let lo:=c*sqrt n/(m*D);let h:=H/(m*D)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have sd:0<sqrt D:=sqrt_pos.mpr dp
  have sn:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have m1:1≤m:=(retained_scale_arithmetic (n:=n) (p:=p) cp cu ru).1
  have mp:0<m:=zero_lt_one.trans_le m1
  have ki:1≤truncOrder (rate n p):=by change 1≤(truncOrder (rate n p):ℝ) at m1;exact_mod_cast m1
  have hp:0<mid:=by dsimp only [mid];positivity
  have tp:0≤top:=by dsimp only [top];positivity
  have sm:q*mid≤1:=by
    have eq:q*mid=c/m:=by dsimp only [q,mid];field_simp;ring
    rw [eq];exact (div_le_one mp).mpr (cu.trans m1)
  have Mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (fun y=>show 0≤(y (0:Fin p))^4 by positivity)).trans (data.1 _).2.2.2
  have cc:=simultaneous_retained_centers (n:=n) P (lo:=lo) (h:=h) data tp (show |(0:ℝ)| *top≤0 by simp) hp tp (0:Fin p) sm
  have hq:|(0:ℝ)|≤0*sqrt D/sqrt n:=by simp
  have bound:=(centered_band_window (n:=n) (p:=p) (L:=0) (A:=0) (B:=0) (U:=0) Mn cp le_rfl le_rfl le_rfl le_rfl (k:=1) le_rfl ki ru hq).2.1
  have law:((sample P n).tilted (fun x=>∑ i, (0:ℝ)*cut top (x i (0:Fin p))))=sample P n:=by
    simp only [zero_mul,Finset.sum_const_zero];exact tilted_zero _
  change ((sample P n).tilted (fun x=>∑i,(0:ℝ)*cut top (x i (0:Fin p)))).real _≤_ at cc
  rw [law] at cc;apply le_trans _ cc;apply measureReal_mono
  rintro x ⟨j,ret,b⟩
  exact ⟨j,Or.inr ⟨ret,bound.trans b.le⟩⟩
  exact measure_ne_top _ _

def looseConstant (M c H:ℝ) :=
  max (max (2*H+midBar M+2*M*(uniformOrderConstant/c^2)) (midBar M+H))
    (max 1 (centerBandConstant M 0 c 0))

theorem loose_mid_cap [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (data:dataClass P M κ K)
    (hn:0≤H) (mn:0≤M) (cp:0<c) (cu:c≤1) (ru:rate n p≤1) (x:Rows n p):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let lo:=c*√n/(m*D)
    let a:=m*D
    let r:=m^2*(√D)^3/√n
    (∀j l:Fin p,|blockAverage univ (midPair P a lo j l) x|≤midBar M) →
    (∀j:Fin p,|blockAverage univ (midThird r lo j) x|≤midBar M) →
    (∀j:Fin p,x∉looseOmitted c H j→|(∑i,x i j)/(n:ℝ)|≤centerBandConstant M 0 c 0*(√D/√n)) →
    LooseGoodMid P c H (looseConstant M c H) x := by
  intro D m lo a r pairs cubes means
  obtain ⟨m1,lp,lm,rp,_,ab,_,_,_,tb⟩:=midScale (n:=n) (p:=p) cp cu ru
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have mp:0<m:=zero_lt_one.trans_le m1
  have ap:0<a:=mul_pos mp dp
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sd:=sqrt_pos.mpr dp
  have sn:=sqrt_pos.mpr np
  have kept (j:Fin p) (ok:x∉looseOmitted c H j):
      (∑i,middle n lo (c*√n/(m*√D)) (x i j))≤H/a:=le_of_not_gt (fun z=>ok (Or.inr (Or.inr z)))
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
    exact (show H+H+(midBar M+2*M*(uniformOrderConstant/c^2)) =
      2*H+midBar M+2*M*(uniformOrderConstant/c^2) by ring).le.trans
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
    have last : (c*√n/(m*√D))/√n*(H/a) ≤ H/S := by
      rw [show c*√n/(m*√D)/√n*(H/a)=H*(c*√n/(m*√D)/√n/a) by ring]
      exact (mul_le_mul_of_nonneg_left tb hn).trans_eq (by unfold S; ring)
    apply (add_le_add first last).trans
    rw [←add_div]
    exact div_le_div_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) sp.le
  · intro j hj
    rw [mul_div_assoc]
    exact (means j hj).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (by positivity))

theorem loose_good_mid (hn:0≤H) (mn:0≤M) (cp:0<c) (cu:c≤1):
    ∃Q:ℝ,0<Q ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      dataClass P M κ K → rate n p≤1 → (sample P n).real {x|¬LooseGoodMid P c H Q x} ≤ 6 * rate n p ^ 2:=by
  refine ⟨looseConstant M c H,zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro n p _ _ P data ru
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let lo:=c*√n/(m*D)
  let a:=m*D
  let r:=m^2*(√D)^3/√n
  let μ:=sample P n
  let G:=fun b:Fin p × Fin p=>{x:Rows n p|midBar M≤|blockAverage univ (midPair P a lo b.1 b.2) x|}
  let C:=fun j:Fin p=>{x:Rows n p|midBar M≤|blockAverage univ (midThird r lo j) x|}
  let F:={x:Rows n p|∃j:Fin p,x∉looseOmitted c H j ∧
    centerBandConstant M 0 c 0*(√D/√n)< |(∑i,x i j)/(n:ℝ)|}
  obtain ⟨m1,lp,_,rp,rq,_,aq,g,h,_⟩:=midScale (n:=n) (p:=p) cp cu ru
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have mp:0<m:=zero_lt_one.trans_le m1
  have ap:0<a:=mul_pos mp dp
  have e₁:μ.real (⋃b,G b)≤2*(rate n p)^2:=by
    apply (measureReal_iUnion_fintype_le G).trans
    apply (sum_le_sum (s:=univ) fun b _=>midGram P data mn dp ap lp b.1 b.2 aq g).trans
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    change (p:ℝ)*p*(2*exp (-3*logSize n p))≤_
    linarith only [pair_budget n p]
  have e₂:μ.real (⋃j,C j)≤2*(rate n p)^2:=by
    apply (measureReal_iUnion_fintype_le C).trans
    apply (sum_le_sum (s:=univ) fun j _=>midCube P data mn dp rp lp j rq h).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (p:ℝ)*(2*exp (-3*logSize n p))≤_
    linarith only [per_column_exception_budget n p]
  have e₃:μ.real F≤2*(rate n p)^2:=by
    apply (loose_center_cap (H:=H) P data cp cu ru).trans
    linarith only [per_column_exception_budget n p]
  have sub:{x:Rows n p|¬LooseGoodMid P c H (looseConstant M c H) x}⊆ (⋃b,G b) ∪ ((⋃j,C j)∪ F):=by
    intro x bad
    by_contra out
    apply bad
    apply loose_mid_cap P data hn mn cp cu ru x
    · exact fun j l=>le_of_not_gt fun z=>out (Or.inl (mem_iUnion.mpr ⟨(j,l),z.le⟩))
    · exact fun j=>le_of_not_gt fun z=>out (Or.inr (Or.inl (mem_iUnion.mpr ⟨j,z.le⟩)))
    · exact fun j hj=>le_of_not_gt fun z=>out (Or.inr (Or.inr ⟨j,hj,z⟩))
  exact ((measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le ..).trans
    (add_le_add e₁ ((measureReal_union_le ..).trans (add_le_add e₂ e₃))))).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.One
end
