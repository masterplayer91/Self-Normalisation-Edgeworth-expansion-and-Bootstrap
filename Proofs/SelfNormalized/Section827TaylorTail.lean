import SelfNormalized.Section827TaylorQuantile
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (momentBound)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {J:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

variable {ν:ProbabilityMeasure ℝ} {η c K B U C r V:ℝ}

theorem sixthWidth_bad [NeZero n] [NeZero p] {M:ℝ} (P:RowLaw p)
    (hm:momentBound P 6 M) (rp:0<r):
    let Q:=Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))
    Q.real {x|¬sixthWidth x≤r}≤((1+p*M)/r)/(n:ℝ)^2:=by
  intro Q
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  refine le_trans ?_ (sixthWidth_tail (n:=n) P M hm rp)
  exact measureReal_mono (μ:=Q) fun _ h=>(lt_of_not_ge h).le

theorem jet_radii_pos (p:ℕ) (ep:0<η) (cp:0<c) (kn:0≤K) (un:0≤U)
    (vp:0<V) (tn:0≤T) (cn:0≤C):
    0<fitRadius η (jetSlope p K c V) (fitCost p K c U C T+jetSlope p K c V) ∧
    0<cutoffCost (jetSlope p K c V) (fitCost p K c U C T+jetSlope p K c V):=by
  have an:=(jetSlope_pos p kn cp vp).le
  have fn:0≤fitCost p K c U C T:=by
    rcases un.eq_or_lt with eq|up
    · rw [←eq]
      simp only [fitCost,jetCost,zero_mul,mul_zero,add_zero]
      positivity
    · exact (fitCost_pos p kn cp up cn tn).le
  have bn:=add_nonneg fn an
  exact ⟨fitRadius_pos ep an bn,cutoffCost_pos _ bn⟩

end SelfNormalized.TwoRunBounds
end
