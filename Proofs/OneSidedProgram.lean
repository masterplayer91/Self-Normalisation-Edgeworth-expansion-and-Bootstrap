import ActualDoubleCubic
import FittedCubicParents
open MeasureTheory Set Filter Real
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir OrdinaryCLT
open PolynomialBandShift (Frame)

def fittedCenter {p n:ℕ}(flag:Bool)(P:RowLaw p)(a:ℝ):ℝ:=
  upperScatterRadius (correl P,a) + (if flag then doubleCubic else quantCubic) (parentFit (n:=n) P a)
def levelCenter {p n:ℕ}(flag:Bool)(P:RowLaw p)(a:ℝ):ℝ:=
  a+(if flag then 0 else biasCubic (parentFit (n:=n) P a))

def wellScaled {p n:ℕ}(x:Rows n p):Prop:=
  ‖EmpiricalMoments.fittedMean x‖≤1 ∧ (∀j,1/4≤ inSample x j j) ∧ (∀j,1/2≤varianceScale x j)

def cutoffCoverage {n p:ℕ}[NeZero p](P:RowLaw p)(t:Rows n p→ℝ):ℝ:=
  (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x|maximum .upper x≤t x}

/-- Conditional or population row-to-coverage step for the two corrected
upper-max cutoffs. The parent moment M and the degrees of the finite
resampling table enter only after all comparison constants. -/
def fittedProgramKernel {p q:ℕ}[NeZero p](F:Frame p q 3)(κ K η b ρ D J:ℝ)(flag:Bool):Prop:=
  ∃A C δ:ℝ,0<A ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n]{M:ℝ}(P:RowLaw p),0≤M→
    standardRows P→momentBound P 4 M→spectralBounds P κ K→
    localBand F P b (A*EmpiricalCube.maxFreq n p) ρ→
    (∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→parentPrice p n M≤δ→
    ∀a∈Icc η (1-η),∀(t:Rows n p→ℝ)(Z:Set (Rows n p)),
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤J*parentPrice p n M→
    (∀x,x∉Z→wellScaled x ∧ |t x-fittedCenter (n:=n) flag (cubeParent x) a|≤J*parentPrice p n (rowFourth x))→
    |cutoffCoverage P t-levelCenter (n:=n) flag P a|≤C*parentPrice p n M

/-- Raw deterministic-trial expansion inverted for the actual resampling
quantile attached to x. No small-price assertion is required outside the
set where that conditional quantile is used. -/
def rawUpperProgram {p q:ℕ}[NeZero p](F:Frame p q 3)(κ K η b ρ:ℝ):Prop:=
  ∃A C δ:ℝ,0<A ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](x:Rows n p),
    LevelFit F x κ K b (A*EmpiricalCube.maxFreq n p) ρ→parentPrice p n (rowFourth x)≤δ→
    ∀a∈Icc η (1-η),|cutoff empirical .upper x a-fittedCenter (n:=n) false (cubeParent x) a|≤C*parentPrice p n (rowFourth x)

end SelfNormalized.EmpiricalPrice
