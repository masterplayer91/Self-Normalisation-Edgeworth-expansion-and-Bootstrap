import SelfNormalized.Section827PopMixMoment
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]
theorem pair_int (hm:momentBound P 6 M) {r:ℝ} (rn:0≤r)
    {f g j q:(Fin p→ℝ)→ℂ}
    (fm:Measurable f) (gm:Measurable g) (jm:Measurable j) (qm:Measurable q)
    (qi:Integrable q (P:Measure (Fin p→ℝ)))
    (pair:∀x,JetPair jetConstant (r*rowAmp x) (f x) (g x) (j x) (q x)):
    let μ:Measure (Fin p→ℝ):=P
    JetPair (mixBudget P) r (∫x,f x ∂μ) (∫x,g x ∂μ) (∫x,j x ∂μ) (∫x,q x ∂μ):=by
  intro μ
  obtain ⟨fi,fl⟩:=mix_integral_bound hm rn (by decide:3≤6) fm (fun x=>(pair x).left)
  obtain ⟨gi,gl⟩:=mix_integral_bound hm rn (by decide:3≤6) gm (fun x=>(pair x).right)
  obtain ⟨ji,jl⟩:=mix_integral_bound hm rn (by decide:3≤6) jm (fun x=>(pair x).cubic)
  refine ⟨rn,mix_budget_one hm,fl,gl,jl,?_,?_,?_⟩
  · have k:=(mix_integral_bound hm rn (by decide:4≤6) ((fm.add gm).div_const 2)
      (fun x=>(pair x).sum4)).2
    rw [integral_div,integral_add fi gi] at k
    exact k
  · have k:=(mix_integral_bound hm rn (by decide:5≤6) (((fm.sub gm).div_const 2).sub jm)
      (fun x=>(pair x).odd5)).2
    rw [integral_sub (show Integrable (fun x=>(f x-g x)/2) μ from (fi.sub gi).div_const 2) ji,integral_div,integral_sub fi gi] at k
    exact k
  have k:=(mix_integral_bound hm rn (by decide:6≤6) (((fm.add gm).div_const 2).sub qm)
      (fun x=>(pair x).even6)).2
  rw [integral_sub (show Integrable (fun x=>(f x+g x)/2) μ from (fi.add gi).div_const 2) qi,integral_div,integral_add fi gi] at k
  exact k

#print axioms pair_int
end SelfNormalized.TwoRunBounds.Pop
end
