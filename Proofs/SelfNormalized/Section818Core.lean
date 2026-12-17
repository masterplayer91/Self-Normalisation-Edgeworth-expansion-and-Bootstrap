import SelfNormalized.Section818CoreGood
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

theorem pair_budget (n p:ℕ) [NeZero n] [NeZero p]:
    (p:ℝ)^2*exp (-3*logSize n p)≤(rate n p)^2:=by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (NeZero.pos p)
  have d1:=logSize_ge_one n p
  have eq:(p:ℝ)^2*exp (-3*logSize n p)*(n:ℝ)=exp (log p+log p+log n-3*logSize n p):=by
    rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log pp,Real.exp_log np,neg_mul,Real.exp_neg];ring
  have small:log (p:ℝ)+log p+log n-3*logSize n p≤0:=by
    unfold logSize;linarith only [Real.log_natCast_nonneg n,Real.log_natCast_nonneg p]
  have z:=((le_div_iff₀ np).mpr (eq.le.trans (exp_le_one_iff.mpr small)):(p:ℝ)^2*exp (-3*logSize n p)≤1/n)
  rw [rate_squared];exact z.trans (div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le)

/-- A single exceptional event suffices for all retained pairs and all
retained columns. No dimension-dependent loss is paid beyond D³/n. -/
theorem good_mid (mn:0≤M) (cp:0<c) (cu:c≤1):
    ∃Q:ℝ,0<Q ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      dataClass P M κ K → rate n p≤1 → (sample P n).real {x|¬GoodMid P c Q x} ≤ 6 * rate n p ^ 2:=by
  refine ⟨midConstant M c,zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro n p _ _ P data ru
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let lo:=c*√n/(m*D)
  let a:=m*D
  let r:=m^2*(√D)^3/√n
  let μ:=sample P n
  let G:=fun b:Fin p × Fin p=>{x:Rows n p|midBar M≤|blockAverage univ (midPair P a lo b.1 b.2) x|}
  let H:=fun j:Fin p=>{x:Rows n p|midBar M≤|blockAverage univ (midThird r lo j) x|}
  let F:={x:Rows n p|∃j:Fin p,x∉omittedColumn c j ∧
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
  have e₂:μ.real (⋃j,H j)≤2*(rate n p)^2:=by
    apply (measureReal_iUnion_fintype_le H).trans
    apply (sum_le_sum (s:=univ) fun j _=>midCube P data mn dp rp lp j rq h).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (p:ℝ)*(2*exp (-3*logSize n p))≤_
    linarith only [per_column_exception_budget n p]
  have e₃:μ.real F≤2*(rate n p)^2:=by
    apply (original_center_cap P data cp cu ru).trans
    linarith only [per_column_exception_budget n p]
  have sub:{x:Rows n p|¬GoodMid P c (midConstant M c) x}⊆ (⋃b,G b) ∪ ((⋃j,H j)∪ F):=by
    intro x bad
    by_contra out
    apply bad
    apply mid_cap P data mn cp cu ru x
    · exact fun j l=>le_of_not_gt fun z=>out (Or.inl (mem_iUnion.mpr ⟨(j,l),z.le⟩))
    · exact fun j=>le_of_not_gt fun z=>out (Or.inr (Or.inl (mem_iUnion.mpr ⟨j,z.le⟩)))
    · exact fun j hj=>le_of_not_gt fun z=>out (Or.inr (Or.inr ⟨j,hj,z⟩))
  exact ((measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le ..).trans
    (add_le_add e₁ ((measureReal_union_le ..).trans (add_le_add e₂ e₃))))).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit
