import PaperStatements
import FixedPopulation
import IndependentPopulation
/-!
# Population results for componentwise self-normalized sums

The declarations in this entry measure the original iid sampling probability.
The product and fixed-dimensional refinements and the higher-order signed
coefficients have separate declarations for direct inspection in the editor.
Writing L = 1 + log p, w = L^(3/2) / sqrt n, b = L^(q/2) / n^((q-2)/2),
Theorem 2.5 bounds the supremum absolute error by C [w^s + b D^(q+1)],
where D = 1 + log_+(1/(b+w^s)). Its coefficients are genuine Gaussian
polynomial densities with the degree, parity and moment properties in the paper.
The module files and pinned build instructions accompany this entry.
-/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments RowCoefficient PopulationAssembly MeasureTheory Real Matrix
open scoped BigOperators Matrix

open IndependentExpansion

/-- The two uniform high-dimensional estimates use the same class constants. -/
def TwoTermPopulationRate (q M κ K b ρ:ℝ) : Prop :=
∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→
    let u:=(ell p)^3/(n:ℝ)
    let bq:=tailScale n p q
    twoTermError P A n≤C*(u+bq*(logCut (bq+u))^(q+1)) ∧
    ((∀i j k,third P i j k=0)→twoTermError P A n≤C*(bq*(logCut bq)^(q+1)))

/-- Under row-coordinate independence only singleton characteristic functions enter. -/
def TwoTermProductRate (q M b ρ:ℝ) : Prop :=
∃C:ℝ,0<C ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P 1 b ρ→
    twoTermError P A n≤C*(tailScale n p q+
       if ∀j,scalarSkew (μ j)=0 then 0 else (ell p)^3/(n:ℝ))

/-- The constant can depend on the fixed dimension; no extra moment is required. -/
def TwoTermFixedRate (q M κ K b ρ:ℝ) : Prop :=
  ∀ p:ℕ, 0<p → ∀ rank:ℝ, 0<rank →
  ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      projectedGap P ⌈rank*(1+log n)⌉₊ b ρ→twoTermError P A n≤C/(n:ℝ)^((q-2)/2)

/-- The last assertion at q=4, for each fixed beta>0. -/
def TwoTermFourthMomentBand (M κ K b ρ:ℝ) : Prop :=
  ∀ β:ℝ, 0<β →
  ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→(n:ℝ)^β≤ell p→
    ∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P 4 M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→twoTermError P A n≤C*((ell p)^3/n)

/-- Theorem 2.1, including both exact-moment refinements and its fourth-moment band. -/
theorem theorem_2_1 {q M κ K b ρ:ℝ} (hq:3<q) (lq:q≤4) (M0:0≤M)
    (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    TwoTermPopulationRate q M κ K b ρ ∧ TwoTermProductRate q M b ρ ∧
    TwoTermFixedRate q M κ K b ρ ∧ (q=4 → TwoTermFourthMomentBand M κ K b ρ) :=
  ⟨theorem_2_1_main hq.le lq M0 kp Kp bp r0 r1,
   IndependentPopulation.independent_two_term hq lq M0 bp r0 r1,
   fun p hp _ hr => theorem_2_1_fixed p hp hq.le lq M0 kp Kp bp r0 r1 hr,
   fun _ _ hβ => four_moments M0 kp Kp bp r0 r1 hβ⟩

end SelfNormalized.Manuscript

#check SelfNormalized.Manuscript.theorem_2_1
#check SelfNormalized.Manuscript.theorem_2_5
#check SelfNormalized.Manuscript.theorem_2_1_fixed
#print axioms SelfNormalized.Manuscript.theorem_2_1
#print axioms SelfNormalized.Manuscript.theorem_2_1_fixed
#print axioms SelfNormalized.Manuscript.four_moments
#print axioms SelfNormalized.Manuscript.theorem_2_5
#print axioms SelfNormalized.Manuscript.higher_order_margin

#print axioms SelfNormalized.IndependentPopulation.independent_two_term
