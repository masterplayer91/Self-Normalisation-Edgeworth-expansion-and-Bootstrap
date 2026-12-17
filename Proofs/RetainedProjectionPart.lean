import RetainedJoin
import RatioSelection
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset Filter Set
open RetainedJoin PopulationAssembly CutProjection CoarseSample ProjectionSummation PhysicalAssembly
open scoped BigOperators Topology

def retainedCap (p:ℕ)(D:ℝ):ℝ→ℝ:=physCap fixedCap (ell p*D^(5/4:ℝ))⁻¹

theorem retainedCapMeas (p:ℕ)(D:ℝ):Measurable (retainedCap p D):=by
  let b:=(ell p*D^(5/4:ℝ))⁻¹
  have m:Measurable (fun v:ℝ=>fixedCap (v/b)):=fixedCap_smooth.continuous.measurable.comp (measurable_id.div_const _)
  exact m.mul (show Measurable CapFourier.root0 by unfold CapFourier.root0;fun_prop)

/-- Exact second conjunct of RetainedJoin.RetainedSampling for the same
deterministic capped curvature for every selected intersection. -/
def projectedPart {n p : ℕ}(P:RowLaw p)(A:mat p)(M K c a L C D:ℝ):Prop:=
  ∀(I:Fin p→Set ℝ), (∀j,(I j).OrdConnected)→(∀j,I j⊆Icc (-sampleHeight M p D) (sampleHeight M p D))→
  ∀ (i : ℕ), 1 ≤ i → i ≤ min (sieveCutoff D (L+1) C K 2) p → ∀ J ∈ (Finset.univ : Finset (Fin p)).powersetCard i,
  let τ:=(D*paperX n p)⁻¹
  |(rowArray n P).real {x|J⊆violations I (modifiedStatistic τ (retainedCap p D) x)}-testedQm P τ n
    (physicalCap L D) A {x|J⊆violations I x}|≤exp (-(a*D))*(c^i*(standardArray p).real {g|J⊆violations I (correlatedObservation A g)})

/-- It is sufficient to prove deletion near the boundary using precisely this
cap. Its measurability and compatibility across all projected laws are fixed. -/
theorem samplingWithSameCap {n p}(P:RowLaw p)(A:mat p)(s:ℕ)(q M K c precision L C Cdel D a b:ℝ)
    (pr:projectedPart (n:=n) P A M K c precision L C D)
    (deletion:∀(I:Fin p→Set ℝ),(∀j,(I j).OrdConnected)→(∀j,I j⊆Icc (-sampleHeight M p D) (sampleHeight M p D))→
     (exp (1-D))^4≤gaussianBoundary A (box I) 0→
     |rectangleMass P n (box I)-(rowArray n P).real {x|modifiedStatistic (D*paperX n p)⁻¹ (retainedCap p D) x∈box I}|≤
      Cdel*(b*D^(q+1)+(b+a)^2)):
      RetainedSampling (n:=n) P A s q M K c precision L C Cdel D a b:=by
  intro I ord bounded reg
  exact ⟨_,retainedCapMeas p D,deletion I ord bounded reg,pr I ord bounded⟩

end SelfNormalized.RowCoefficient
