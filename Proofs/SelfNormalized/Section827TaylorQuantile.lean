import SelfNormalized.Section827TaylorCentered
import SelfNormalized.Section827TaylorInterpolate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {J:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

variable [NeZero n] [NeZero p]
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r V:ℝ}

/-- Two fitted quantiles recover the moment-one correction at the
unperturbed level. The budget includes the nonlinear inversion error. -/
theorem jet_quantile
    (design:EvenDesign w χ (η/2) c K H B U C x)
    (lip:JetLip w χ (η/2) c V x)
    (ep:0<η) (eu:η<1/2) (cp:0<c) (kn:0≤K) (un:0≤U) (vp:0<V) (tn:0≤T) (hn:0≤H) (cn:0≤C)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s)
    (le:1/(n:ℝ)^2≤(η/2)/(16*p)) (cent:a∈Icc η (1-η))
    (sm:sixthWidth x≤fitRadius η (jetSlope p K c V)
      (fitCost p K c U C T+jetSlope p K c V)):
    |(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3
          -(a-jetAdjustment (jetBand w χ x (a,0)) 1 x)|≤
      cutoffCost (jetSlope p K c V) (fitCost p K c U C T+jetSlope p K c V)*sixthWidth x:=by
  have eh:0<η/2:=by positivity
  have ha:a∈Icc (η/2) (1-η/2):=⟨by linarith only [cent.1,ep],by linarith only [cent.2,ep]⟩
  have hp:=jet_in_area (p:=p) eh ha
  have an:=(jetSlope_pos p kn cp vp).le
  have fn:0≤fitCost p K c U C T:=by
    rcases un.eq_or_lt with eq|up
    · rw [←eq]
      simp only [fitCost,jetCost,zero_mul,mul_zero,add_zero]
      positivity
    · exact (fitCost_pos p kn cp up cn tn).le
  have bn:=add_nonneg fn an
  refine jet_interpolate (fun r t=>jetAdjustment (jetBand w χ x (t,0)) r x)
      ep eu cent an bn (sixthWidth_pos x) sm ?_ ?_
  · exact jet_adjust_affine kn design.size design.damp cp vp.le (lip.1 _ hp)
  intro ν r law
  have hr:=jet_run_le law
  refine ⟨(jet_adjust kn design.size design.damp cp vp.le (lip.1 _ hp) hr).2,?_,?_⟩
  · intro t ht
    have mv:=lip.move design kn cp vp.le hr (jet_in_area eh ht) hp
    have e:‖(t,(0:ℝ))-(a,(0:ℝ))‖=|t-a|:=by simp [Prod.norm_def]
    rw [e] at mv
    exact mv
  · intro t ht
    exact jet_centered law design lip eh cp kn un vp tn hn q sym le ht

#print axioms jet_quantile

end SelfNormalized.TwoRunBounds
end
