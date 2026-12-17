import SelfNormalized.Section827JoinArea
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

/-- One common correction, in expectation for the original rank and
sample by sample for the fitted quantile. -/
structure Matches (P:RowLaw p) (n:ℕ) (η L J A F:ℝ)
    (h:ℝ→Rows n p→ℝ) (W:Set (Rows n p)):Prop where
  prob:(sample P n).real W≤L/(n:ℝ)^2
  bounded:∀a∈Icc η (1-η),∀x,|h a x|≤J
  integrable:∀a∈Icc η (1-η), Integrable (h a) (sample P n)
  center:∀a∈Icc η (1-η),|cdf P n a-a-(∫x,h a x ∂sample P n)|≤L/(n:ℝ)^2
  move:∀a∈Icc η (1-η),∀x∉W,
    |displacement a x-h a x|≤F*sixthWidth x ∧
    |displacement a x|≤A*√(sixthWidth x)+F*sixthWidth x

theorem joint_expansion (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃L J A F:ℝ,0<L ∧ 0<J ∧ 0<A ∧ 0<F ∧
    ∀n:ℕ,∀[NeZero n],L<(n:ℝ)^2 →
    ∃(w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p) (W:Set (Rows n p)),
      Matches P n η L J A F (commonBias w χ d₀) W:=by
  have eh:=half_pos ep
  obtain ⟨L,N,c,K,H,B,U',C,T,V,J,χ,lp,np,cp,k,h,b',up',cc,tp,vp,jp,zero,good⟩:=
    coupled_design P std hm sp kp up gap bp ru eh (by linarith)
  let A:=jetSlope p K c V
  let E:=fitCost p K c U' C T + A
  let F:=cutoffCost A E
  let d:=fitRadius η A E
  have ap:0<A:=adjustCost_pos k.le cp vp _
  have ee:0<E:=add_pos (fitCost_pos p k.le cp up' cc.le tp.le) ap
  obtain ⟨dp,fp⟩:=jet_radii_pos p ep cp k.le up'.le vp tp.le cc.le

  let G:=L+|(1+p*M)/d|+N
  have ng:N≤G:=le_add_of_nonneg_left (by positivity)
  refine ⟨G,J,A,F+(T+16*p),np.trans_le ng,jp,ap,by positivity,?_⟩
  intro n inst large
  obtain ⟨w,Mol,d₀,q,sym,le,pop,env,bd⟩:=good n (ng.trans_lt large)
  let bad:={x:Rows n p|¬CoupledDesign w χ (η/2) c K H B U' C V T d₀ x}
  let rare:={x:Rows n p|¬sixthWidth x≤d}
  have half (t:ℝ) (ht:t∈Icc η (1-η)):t∈Icc (η/2) (1-η/2):=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨w,χ,d₀,bad∪rare,?_,fun a ha=>env a (half _ ha),
    fun a ha=>(pop a (half _ ha)).1,fun a ha=>(pop a (half _ ha)).2.trans
      (div_le_div_of_nonneg_right ng (sq_nonneg _)),?_⟩
  · have v:=(sixthWidth_bad (n:=n) P hm dp)
    refine (measureReal_union_le ..).trans ((add_le_add bd v).trans ?_)
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by unfold G;linarith [le_abs_self ((1+p*M)/d)]) (sq_nonneg _)
  intro a ha x goodx
  have g:CoupledDesign w χ (η/2) c K H B U' C V T d₀ x:=
    not_not.mp (fun h=>goodx (Or.inl h))
  have sm:sixthWidth x≤d:=not_not.mp (fun h=>goodx (Or.inr h))
  have est:|displacement a x-rankJet w χ x a 1|≤F*sixthWidth x:=by
    rw [abs_sub_comm]
    have v:=jet_quantile g.design g.lip ep eu cp k.le up'.le vp tp.le h cc.le q sym le ha sm
    unfold displacement rankJet
    rw [show ∀m a t:ℝ,t-(a-m)=m-(a-t) by intros;ring]
    exact v
  have price:=g.near a (half _ ha)
  have high:|rankJet w χ x a 1|≤A*√(sixthWidth x):=
    (jet_adjust k.le g.design.size g.design.damp cp vp.le
      (g.lip.1 _ (jet_in_area eh (half a ha))) (r:=1) (by norm_num)).2
  have lower:1/(n:ℝ)^2≤sixthWidth x:=by
    unfold sixthWidth
    exact le_add_of_nonneg_right (by positivity)
  have pn:=mul_le_mul_of_nonneg_left lower (by positivity:0≤T+16*p)
  have m0:0≤(T+16*p)*sixthWidth x:=mul_nonneg (by positivity) (sixthWidth_pos x).le
  constructor
  · rw [add_mul]
    refine (abs_sub_le _ (rankJet w χ x a 1) _).trans (add_le_add est ?_)
    rw [abs_sub_comm]
    exact price.trans (by simpa only [←mul_div_assoc,mul_one] using pn)
  rw [add_mul]
  have ra:=abs_add_le (displacement a x-rankJet w χ x a 1) (rankJet w χ x a 1)
  rw [sub_add_cancel] at ra
  linarith only [ra,est,high,m0]

#print axioms joint_expansion
end Pop

end SelfNormalized.TwoRunBounds
end
