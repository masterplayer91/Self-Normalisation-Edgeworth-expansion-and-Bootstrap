import SelfNormalized.Section827WideDesign
import SelfNormalized.Section827TaylorTail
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

def rankJet (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (x:Rows n p) (t r:ℝ):ℝ:=
  jetAdjustment (jetBand w χ x (t,0)) r x

/-- The expansion holds simultaneously for every central rank and both fitted multipliers. -/
structure RankJetEvent (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (η A E F:ℝ) (x:Rows n p):Prop where
  size:∀t∈Icc (η/2) (1-η/2),∀r:ℝ,|r|≤5→|rankJet w χ x t r|≤A*√(sixthWidth x)
  moving:∀t∈Icc (η/2) (1-η/2),∀s∈Icc (η/2) (1-η/2),∀r:ℝ,|r|≤5→
    |rankJet w χ x t r-rankJet w χ x s r|≤A*√(sixthWidth x)*|t-s|
  affine:∀t∈Icc (η/2) (1-η/2),
    (8*rankJet w χ x t 3-5*rankJet w χ x t (21/5))/3=rankJet w χ x t 1
  fit:∀ν r,runPair ν r → ∀t∈Icc (η/2) (1-η/2),
    |fittedRankCDF ν x t-(t+rankJet w χ x t r)|≤E*sixthWidth x
  cutoff:∀a∈Icc η (1-η),
    |(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3
      -(a-rankJet w χ x a 1)|≤F*sixthWidth x

theorem two_run_rank_expansion (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃(L A E F T:ℝ)(χ:ScatterSpace p→ℝ),0<L ∧ 0<A ∧ 0<E ∧ 0<F ∧ 0<T ∧ χ 0=1 ∧
    ∀n:ℕ,∀[NeZero n],∃(w:NumSpace p→ℂ)(Mol:NumSpace p→ℝ),
    KernelLaw n T w Mol ∧ (∀s,w (-s)=w s) ∧
    let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    Q.real {x|¬ RankJetEvent w χ η A E F x}≤L/(n:ℝ)^2 ∧
    Integrable sixthWidth Q ∧ (∫x,sixthWidth x ∂Q)≤(1+p*M)/(n:ℝ)^2:=by
  have eh:=half_pos ep
  obtain ⟨L,c,K,H,B,U',C,T,V,χ,lp,cp,k,h,b',up',cc,tp,vp,zero,good⟩:=
    regular_joint_enclosure P std hm sp kp up gap bp ru eh (by linarith)
  let A:=jetSlope p K c V
  let E:=fitCost p K c U' C T + A
  let F:=cutoffCost A E
  let d:=fitRadius η A E
  have ap:0<A:=adjustCost_pos k.le cp vp _
  have ee:0<E:=add_pos (fitCost_pos p k.le cp up' cc.le tp.le) ap
  obtain ⟨dp,fp⟩:=jet_radii_pos p ep cp k.le up'.le vp tp.le cc.le
  refine ⟨L+|(1+p*M)/d|,A,E,F,T,χ,by positivity,ap,ee,fp,tp,zero,?_⟩
  intro n inst
  obtain ⟨w,Mol,q,sym,bd⟩:=good n
  refine ⟨w,Mol,q,sym,?_⟩
  intro Q
  refine ⟨?_,sixthWidth_mean P M hm⟩
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add bd ((sixthWidth_bad P hm dp).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)))))
  intro x bad
  by_cases sm:sixthWidth x≤d
  · left
    rintro ⟨design,lip,le⟩
    apply bad
    constructor
    · intro t ht r hr
      exact (jet_adjust k.le design.size design.damp cp vp.le (lip.1 _ (jet_in_area eh ht)) hr).2
    · intro t ht s hs r hr
      have e:=lip.move design k.le cp vp.le hr (jet_in_area eh ht) (jet_in_area eh hs)
      have l:‖(t,(0:ℝ))-(s,(0:ℝ))‖=|t-s|:=by simp [Prod.norm_def]
      rw [l] at e
      exact e
    · intro t ht
      exact jet_adjust_affine k.le design.size design.damp cp vp.le (lip.1 _ (jet_in_area eh ht))
    · intro ν r law t ht
      exact jet_centered law design lip eh cp k.le up'.le vp tp.le h q sym le ht
    · intro a ha
      exact jet_quantile design lip ep eu cp k.le up'.le vp tp.le h cc.le q sym le ha sm
  · exact Or.inr sm

#print axioms two_run_rank_expansion

end SelfNormalized.TwoRunBounds
end
