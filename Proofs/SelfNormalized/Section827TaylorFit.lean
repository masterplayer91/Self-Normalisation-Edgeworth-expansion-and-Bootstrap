import SelfNormalized.Section827TaylorEnclosure
import SelfNormalized.Section827JetIntegral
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
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r:ℝ}

/-- Fitted CDF budget after adding the rank, Gaussian and Fourier errors. -/
def fitCost (p:ℕ) (K c U C T:ℝ):ℝ:=
  C+(T+16*p+jetCost K c U (4*firstOrder p (scatterOrder p)))

theorem fitCost_pos (p:ℕ) (kn:0≤K) (cp:0<c) (up:0<U) (cn:0≤C) (tn:0≤T):
    0<fitCost p K c U C T:=by
  have jp:=jetCost_pos kn cp up (4*firstOrder p (scatterOrder p))
  unfold fitCost
  positivity

/-- A common budget for either wild law and every central level.
Each side uses the correction corresponding to its own aperture. -/
theorem jet_fitted
    (law:runPair ν r) (design:EvenDesign w χ η c K H B U C x)
    (ep:0<η) (cp:0<c) (kn:0≤K) (un:0≤U) (tn:0≤T) (hn:0≤H)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s) (t:ℝ) (ht:t∈Icc η (1-η)):
    let F:=fitCost p K c U C T
    t+jetAdjustment (scatterWeight 4 n (boxProfile w χ (inset n (chartWidth x t)))) r x
      -F*sixthWidth x≤fittedRankCDF ν x t ∧
    fittedRankCDF ν x t≤
      t+jetAdjustment (scatterWeight 4 n (boxProfile w χ (outset n (chartWidth x t)))) r x
        +F*sixthWidth x:=by
  refine jet_sandwich law design ep tn hn q t ht (fun g=>jetAdjustment g r x)
    (jetCost K c U (4*firstOrder p (scatterOrder p))) ?_
  intro ψ h
  exact jet_prediction law design.damp cp kn design.size un h.2
    (scatterWeight_even (boxProfile_even sym χ ψ) 4 n)

end SelfNormalized.TwoRunBounds
end
