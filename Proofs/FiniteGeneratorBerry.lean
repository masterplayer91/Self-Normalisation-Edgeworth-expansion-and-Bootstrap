import GeneratedBerryEsseen
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary EmpiricalTwoBands OrdinaryCLT EmpiricalThird ProjectedSandwich ShiftedInversion
/-- Encode all finite empirical parent arrays on a single fixed measurable
seed space; the constant lies before both the size of the parent and the
number of iid summands drawn from it. -/
theorem finite_generated_orthant_berry (p:ℕ)[NeZero p]{κ Λ B κ₀:ℝ}
    (kp:0<κ)(bp:0<B)(lp:0<κ₀):
    ∃C:ℝ,0≤C ∧ ∀(m:ℕ)[NeZero m](X:Fin m→Vec p)(P:RowLaw p),
      (indexLaw m).map X=(P:Measure (Vec p))→ScoreCore (indexLaw m) (fun z=>toEucl (X z)) (1/2) B κ₀→
      (∀i,(∫x:Vec p,x i ∂(P:Measure (Vec p)))=0)→∀M:ℝ,0≤M→momentBound P 3 M→spectralBounds P κ Λ→
      ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→∀n:ℕ,1≤n→∀{h:ℝ},0<h→(n:ℝ)*h^2=1→∀t:Vec p,
      |cdf (sums ((P:Measure (Vec p)).map (fun x=>h • x)) n) t-cdf (factorLaw A) t|≤C*(1+M)*h:=by
  obtain ⟨C,cp,rate⟩:=generated_orthant_berry p ℕ (Λ:=Λ) kp bp lp
  refine ⟨C,cp,?_⟩
  intro m _ X P gen core
  let ι:=fun i:Fin m=>(i:ℕ)
  let r:=fun k:ℕ=>(k:Fin m)
  let μ:=(indexLaw m).map ι
  have im:Measurable ι:=measurable_of_finite _
  have rm:Measurable r:=measurable_of_countable _
  haveI:IsProbabilityMeasure μ:=isProbabilityMeasure_map im.aemeasurable
  have retract:r∘ι=id:=by funext i;apply Fin.ext;change i.val%m=i.val;exact Nat.mod_eq_of_lt i.isLt
  have mp:MeasurePreserving r μ (indexLaw m):=by
    refine ⟨rm,?_⟩;dsimp only [μ];rw [Measure.map_map rm im,retract,Measure.map_id]
  have xm:=measurable_of_finite X
  have project:μ.map (fun k=>X (r k))=(P:Measure (Vec p)):=by rw [←gen,←mp.map_eq,Measure.map_map xm rm];rfl
  exact rate μ _ (xm.comp rm) P project (score_pullback _ _ _ mp _ (toEucl_m.comp xm) core)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.finite_generated_orthant_berry
