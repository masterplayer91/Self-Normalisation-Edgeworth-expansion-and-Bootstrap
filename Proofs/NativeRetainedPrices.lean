import NativeAmplitudeBudget
import IntegratedTwoDefects
import IntegratedThreeDefect
open Real Set MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalCalibration
open PolynomialBandShift (Frame)

/-- A single fixed-dimension price for the complete native one-, two-, and
three-defect error, uniformly in the parent, empirical budget, and sample size. -/
theorem native_retained_prices {p k:ℕ}[NeZero p](F:Frame p k 4):
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p){M H:ℝ},0≤M→standardRows P→momentBound P 6 M→0≤H→∀n:ℕ,
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    let W:=branchWeight F
    let J:=fun j:ℕ=>∫o,W o^j ∂μ
    (∀k≤6,Integrable (fun z=>W z^k) μ) ∧
      2*H*J 6/(n:ℝ)^2+12*H*J 2*J 6/(n:ℝ)^2+24*H*(J 2)^2*J 6/(n:ℝ)^2≤C*H*(1+M)/(n:ℝ)^2:=by
  obtain ⟨L,K,lp,kp,ub⟩:=branch_moment_budget F
  let C:=(2+12*L+24*L^2)*K
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro P M H mp st mom hp n μ W J
  obtain ⟨im,b2,b6⟩:=ub P mp st mom
  change J 2≤L at b2;change J 6≤K*(1+M) at b6
  have z2:0≤J 2:=integral_nonneg fun _=>sq_nonneg _
  have z6:0≤J 6:=integral_nonneg (fun z=>by change 0≤W z^6;positivity)
  have j2:=pow_le_pow_left₀ z2 b2 2
  have lo:2+12*J 2+24*(J 2)^2≤2+12*L+24*L^2:=by linarith
  refine ⟨im,?_⟩
  rw [←add_div,←add_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have bb:=mul_le_mul lo b6 z6 (show 0≤2+12*L+24*L^2 by positivity)
  have v:=mul_le_mul_of_nonneg_left bb hp
  dsimp only [C];linarith only [v]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_retained_prices
