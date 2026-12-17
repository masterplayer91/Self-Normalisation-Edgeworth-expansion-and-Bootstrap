import SelfNormalized.Section829Ready
import SelfNormalized.Section828Bridge
import SelfNormalized.Section828GaussUnit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p]
theorem joined_design_plus (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η≤1/2):
    ∃(L N c K H B V C T Z D:ℝ)(χ:ScatterSpace p→ℝ),0<L ∧ 0<N ∧ 0<c ∧ 0<K ∧ 0≤H ∧ 0<B ∧
    0<V ∧ 0<C ∧ 0<T ∧ 0<Z ∧ 0<D ∧
    4*D≤1/2 ∧ 36*(p:ℝ)*(4*D)≤κ/2 ∧ ChartReady η D H (correl P) χ ∧ CutLip χ ∧
    ∀n:ℕ,∀[NeZero n],N<(n:ℝ)^2 →
    ∃(w:NumSpace p→ℂ)(Mol:NumSpace p→ℝ)(d₀:Rows n p),KernelLaw n T w Mol ∧ (∀s,w (-s)=w s) ∧
    1/(n:ℝ)^2≤η/(16*p) ∧ BiasExpansion P w χ d₀ η N ∧
    d₀∉badScatter P n D ∧ (∀v,2*D<‖v‖→χ v=0) ∧
    JetLip w χ η (κ/4) Z d₀ ∧ JetLip w χ η (doubleRate b ρ) Z d₀ ∧
    (∀t∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t))) ∧
    (sample P n).real {x|¬CoupledDesign w χ η c K H B V C Z T d₀ x}≤L/(n:ℝ)^2:=by
  obtain ⟨c,F,cp,fp,ok⟩:=path_damping_finite P gap bp ru
  have pos:=lt_min (lt_min cp (mixRate_pos bp ru)) (lt_min (show 0<κ/4 by positivity) (doubleRate_pos bp ru))
  obtain ⟨D,H,Z,χ,dp,hn,zp,ds,sm,ready,lχ,jets⟩:=(pop_correlation P std hm sp).ready_support_lip kp up ep eu pos
  obtain ⟨A,ap,near⟩:=regular_scatter P hm (show 0<D/3 by positivity) ep
  obtain ⟨K,L,kp',lp,sz⟩:=size_upper_rate P M hm
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p cp hn 4 (scatterOrder p)
  obtain ⟨T,tp,kern⟩:=symmetric_kernel_exists p
  let B:=evenBudget p c K V
  let C:=T+B+scatterCost p K D
  have bp':0<B:=evenBudget_pos p cp kp'.le vp
  have cp':0<C:=add_pos_of_pos_of_nonneg (add_pos tp bp') (scatterCost_nn p kp'.le D)

  obtain ⟨N,np,pop⟩:=fixed_population P std hm gap bp ru ep dp hn zp tp ready
  refine ⟨A+L+F,N,c,K,H,B,V,C,T,Z,D,χ,by positivity,np,cp,kp',hn,bp',vp,cp',tp,zp,dp,ds,sm,ready,lχ,?_⟩
  intro n inst large
  obtain ⟨d₀,hd,le,bd⟩:=pop n large
  obtain ⟨w,Mol,q,sym⟩:=kern n (NeZero.pos _)
  have nd:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  obtain ⟨cut,jd,sd⟩:=jets d₀ nd w q.wc q.bd
  have db:=bd w Mol q sym (lift_lip pos ((min_le_left ..).trans (min_le_right ..)) jd)
  refine ⟨w,Mol,d₀,q,sym,le,db,hd,cut,
    lift_lip pos ((min_le_right ..).trans (min_le_left ..)) jd,
    lift_lip pos ((min_le_right ..).trans (min_le_right ..)) jd,sd,?_⟩
  rw [add_div,add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add (near n) (sz n))) (ok n)))
  intro x bad
  by_cases s:K≤∑i,normalizedSize x i^2
  · exact Or.inl (Or.inr s)
  by_cases d:PathDamping (rawFeature p 4) c x
  · left;left;intro localOK

    have nearD:=le_trans localOK.1 (min_le_left ..)
    have near':‖scatterEntry (normalizedRows x)-correl P‖≤min D (1/2):=
      le_min (nearD.trans (by linarith)) (localOK.1.trans (min_le_right ..))
    have ex:=even_design_of_local ep eu cp kp'.le vp.le dp tp.le q (wt n) ready le
      std near' d (le_of_not_ge s)
    have xx:=near'.trans (min_le_left ..)
    obtain ⟨_,jx,sx⟩:=jets x xx w q.wc q.bd
    apply bad
    refine ⟨ex,lift_lip pos ((min_le_left ..).trans (min_le_left ..)) jx,sx,?_⟩
    intro t ht
    have unit:=fun v hv=>((ready le x xx t ht w q.wc q.bd).2.1 v hv).1
    have v:=transferred_adjustment dp hd (show x∉badScatter P n D from not_not.mpr nearD)
      unit kp'.le ex.size ex.damp cp hn hn (sd t ht) (sx t ht) q tp.le (ex.center t ht)
      (ep.trans_le ht.1) (by linarith [ht.2]) ex.floor
    unfold commonBias rankJet recoveredIntegral
    rw [sub_sub]
    exact v
  exact Or.inr d


#print axioms joined_design_plus

end SelfNormalized.TwoRunBounds.Pop
end
