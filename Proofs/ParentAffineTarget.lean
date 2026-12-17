import WellScaledFaces
open MeasureTheory Real Set Filter Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint EmpiricalCube
open PolynomialBandShift (Frame)

/-- Probability of the linearized fitted event at its deterministic population
corner, measured on the original iid array with the specified bounded row
representative. -/
def affineCoverage {p n:ℕ}(flag:Bool)(P:RowLaw p)(D a:ℝ):ℝ:=
  let μ:Measure (Vec p):=P
  let X:=capRow (p:=p) (D*sqrt n)
  let h:=(sqrt (n:ℝ))⁻¹
  (Measure.pi (fun _:Fin n=>μ)).real {w|∀j,h*(∑i,fittedScore flag μ X a h (w i) j)≤fittedCorner flag μ X a h j}

def affineParentProgram {p q:ℕ}(F:Frame p q 3)(κ K η b ρ D:ℝ)(flag:Bool):Prop:=
  ∃G C δ:ℝ,0<G ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n]{M:ℝ}(P:RowLaw p),0≤M→
    standardRows P→momentBound P 4 M→spectralBounds P κ K→localBand F P b (G*maxFreq n p) ρ→
    (∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→parentPrice p n M≤δ→
    ∀a∈Icc η (1-η),|affineCoverage (n:=n) flag P D a-levelCenter (n:=n) flag P a|≤C*parentPrice p n M

end SelfNormalized.EmpiricalPrice
