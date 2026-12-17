import SelfNormalized.Section827SymmetryTensorReady
import SelfNormalized.Section827TaylorQuantile
import SelfNormalized.Section827SymmetryEnclosure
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

theorem regular_tensor_enclosure (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η≤1/2):
    ∃(L c K H B V C T Z:ℝ)(χ:ScatterSpace p→ℝ),0<L ∧ 0<c ∧ 0<K ∧ 0≤H ∧ 0<B ∧
    0<V ∧ 0<C ∧ 0<T ∧ 0<Z ∧ χ 0=1 ∧ ∀n:ℕ,∀[NeZero n],
    ∃(w:NumSpace p→ℂ)(Mol:NumSpace p→ℝ),KernelLaw n T w Mol ∧ (∀s,w (-s)=w s) ∧
    (Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))).real
      {x|¬(EvenDesign w χ η c K H B V C x ∧ (JetLip w χ η c Z x ∧
       ∀t∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth x t))) ∧
        1/(n:ℝ)^2≤η/(16*p))}≤L/(n:ℝ)^2:=by
  obtain ⟨c,F,cp,fp,ok⟩:=path_damping_finite P gap bp ru
  obtain ⟨D,H,Z,χ,dp,hn,zp,ready,jets⟩:=(pop_correlation P std hm sp).tensor_ready kp up ep eu cp
  obtain ⟨A,ap,near⟩:=regular_scatter P hm dp ep
  obtain ⟨K,L,kp',lp,sz⟩:=size_upper_rate P M hm
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p cp hn 4 (scatterOrder p)
  obtain ⟨T,tp,kern⟩:=symmetric_kernel_exists p
  let B:=evenBudget p c K V
  let C:=T+B+scatterCost p K D
  have bp':0<B:=evenBudget_pos p cp kp'.le vp
  have cp':0<C:=add_pos_of_pos_of_nonneg (add_pos tp bp') (scatterCost_nn p kp'.le D)
  refine ⟨A+L+F,c,K,H,B,V,C,T,Z,χ,by positivity,cp,kp',hn,bp',vp,cp',tp,zp,
    cutoff_value P hm dp ep eu ready,?_⟩
  intro n inst
  obtain ⟨w,Mol,q,sym⟩:=kern n (NeZero.pos _)
  refine ⟨w,Mol,q,sym,?_⟩
  rw [add_div,add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add (near n) (sz n))) (ok n)))
  intro x bad
  by_cases s:K≤∑i,normalizedSize x i^2
  · exact Or.inl (Or.inr s)
  by_cases d:PathDamping (rawFeature p 4) c x
  · left;left;intro localOK
    exact bad ⟨even_design_of_local ep eu cp kp'.le vp.le dp tp.le q (wt n) ready localOK.2
      std localOK.1 d (le_of_not_ge s),
      jets x (localOK.1.trans (min_le_left ..)) w q.wc q.bd,localOK.2⟩
  exact Or.inr d

#print axioms regular_tensor_enclosure

end SelfNormalized.TwoRunBounds
end
