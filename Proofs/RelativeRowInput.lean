import IndependentScalarCriterion
import ScalarUnsmoothed
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

/-- Population form of the one-dimensional Taylor correction on the original
row experiment, using the manuscript's ordinary moderate-deviation window. -/
def rowRelativeInput (q M b ρ C c:ℝ):Prop:=
  ∀(n p:ℕ),0<n→∀(P:RowLaw p)(j:Fin p)(weak:Bool)(x:ℝ),0≤x→
  momentBound P q M→standardRows P→projectedGap P 1 b ρ→
  let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
  let h:=1+x
  let r:=(sqrt (n:ℝ))⁻¹
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let X:=fun y:Fin n→Vec p=>Deletion.root (fun i=>y i j)
  rowU q n*h^q≤c→(γ≠0→ rowW 1 n*h^3≤c)→
  |μ.real (X ⁻¹' ScalarTangent.scalarUpper weak x)-CriticalProducts.survival GaussianSymbols.normal x+
       γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤
    C*(CriticalProducts.survival GaussianSymbols.normal x)*(rowU q n*h^q+rowV γ n*h^6)

def nativeRelativeInput (q M b ρ:ℝ):Prop:=
  ∃η B:ℝ,0<η ∧ 0<B ∧ ∀ᶠ τ:ℝ in atTop,∀ {p n:ℕ}(P:RowLaw p)(j:Fin p)(r x h:ℝ)(weak:Bool),
  2≤n → (n:ℝ)*r^2=1 → 0<r → 0≤x → max 1 x≤h → r*h*τ=1 → momentBound P q M → standardRows P → projectedGap P 1 b ρ →
  let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
  let u:=|γ| *r*h^3
  let F:=(n:ℝ)*τ^(-q)
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let X:=fun y:Fin n→Vec p=>Deletion.root (fun i=>y i j)
  F≤η → u≤η → |μ.real (X ⁻¹' ScalarTangent.scalarUpper weak x)-CriticalProducts.survival GaussianSymbols.normal x+
        γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤B*(CriticalProducts.survival GaussianSymbols.normal x)*(F+u^2)

end SelfNormalized.IndependentExpansion
