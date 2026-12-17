import SelfNormalized.Section827SymmetryRare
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

theorem cutoff_value (P:RowLaw p) (hm:momentBound P 6 M) (dp:0<D) (ep:0<η)
    (eu:η≤1/2) (ready:ChartReady η D H (correl P) χ):χ 0=1:=by
  obtain ⟨A,ap,good⟩:=regular_scatter P hm dp ep
  obtain ⟨n,nn⟩:=exists_nat_gt (A+1)
  have np:0<(n:ℝ):=by linarith
  letI:NeZero n:=⟨by exact_mod_cast np.ne'⟩
  let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
  letI:IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  have lt:A/(n:ℝ)^2<1:=(div_lt_one (by positivity)).mpr (by nlinarith)
  by_contra z
  have e:Q.real univ≤A/(n:ℝ)^2:=by
    refine (measureReal_mono ?_).trans (good n)
    intro x _ hg
    have h:=(ready hg.2 x (hg.1.trans (min_le_left ..)) η ⟨le_rfl,by linarith⟩
      (fun _=>0) continuous_const (by simp)).2.1 0 (fun _ _=>by simp [dp])
    exact z h.1
  rw [measureReal_univ_eq_one] at e
  exact (not_le_of_gt lt) e

/-- Simultaneous good event for the symmetrized Fourier expansions. The
choice of the frequency and spatial kernel depends on the size n, not
the observations, the multiplier law or the rank level. -/
theorem regular_even_enclosure (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η≤1/2):
    ∃(L c K H B V C T:ℝ)(χ:ScatterSpace p→ℝ),0<L ∧ 0<c ∧ 0<K ∧ 0≤H ∧ 0<B ∧
    0<V ∧ 0<C ∧ 0<T ∧ χ 0=1 ∧ ∀n:ℕ,∀[NeZero n],
    ∃(w:NumSpace p→ℂ)(Mol:NumSpace p→ℝ),KernelLaw n T w Mol ∧ (∀s,w (-s)=w s) ∧
    (Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))).real
      {x|¬EvenDesign w χ η c K H B V C x}≤L/(n:ℝ)^2:=by
  obtain ⟨D,H,χ,dp,hn,ready⟩:=(pop_correlation P std hm sp).ready kp up ep
  obtain ⟨A,ap,near⟩:=regular_scatter P hm dp ep
  obtain ⟨K,L,kp',lp,sz⟩:=size_upper_rate P M hm
  obtain ⟨c,F,cp,fp,ok⟩:=path_damping_finite P gap bp ru
  obtain ⟨V,vp,wt⟩:=spectral_of_smoothBand p cp hn 4 (scatterOrder p)
  obtain ⟨T,tp,kern⟩:=symmetric_kernel_exists p
  let B:=evenBudget p c K V
  let C:=T+B+scatterCost p K D
  have bp':0<B:=evenBudget_pos p cp kp'.le vp
  have cp':0<C:=add_pos_of_pos_of_nonneg (add_pos tp bp') (scatterCost_nn p kp'.le D)
  refine ⟨A+L+F,c,K,H,B,V,C,T,χ,by positivity,cp,kp',hn,bp',vp,cp',tp,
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
    exact bad (even_design_of_local ep eu cp kp'.le vp.le dp tp.le q (wt n) ready localOK.2
      std localOK.1 d (le_of_not_ge s))
  exact Or.inr d

#print axioms regular_even_enclosure

end SelfNormalized.TwoRunBounds
end
