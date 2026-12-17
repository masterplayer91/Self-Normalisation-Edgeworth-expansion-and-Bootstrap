import SelfNormalized.Section818Clamp
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)
open SelfNormalized.WildCube (PointwiseMSE bracket_cost_mean bracketCost bracket_or_cost bracket_cost_pos)

/-- The full-sample coverage lies between two functions of the original
rows. Both use the same quadratic width. No multiplier probabilities
remain on the two sides of the interval. -/
theorem projected_coverage {η β u γ:ℝ} (h:Parameters ν B η β M κ U u γ)
    (cp:0<c) (cu:c≤1/8):
    ∃ K d Z z V Y J:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧ 0≤Z ∧ 0≤z ∧ 0≤Y ∧ 0≤J ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀ a∈Icc η (1-η),
    let W:=quadraticWidth (n:=n) P A c (factorRadius A a) Z z V Y J
    let r:=K*(logSize n p^3/n)
    Charge (sample P n) W r ∧
    (sample P n).real (lowerTest P A c a d W)-a-r ≤ signedError ν n P a ∧
    signedError ν n P a ≤ (sample P n).real (upperTest P A c a d W)-a+r :=by
  obtain ⟨K,d,Z,z,V,Y,J,kp,dp,du,Zn,zn,yn,jn,main⟩:=conditional_gram_expansion h cp cu
  refine ⟨K,d,Z,z,V,Y,J,kp,dp,du,Zn,zn,yn,jn,?_⟩
  intro n p _ _ P A data fac a ha W r
  let s:=factorRadius A a
  have ep:=h.eta_pos
  have fh:curve A s=a:=reference_level P A data.std fac ep ha
  obtain ⟨E,ee,charge,out⟩:=main n p P A data fac s (by rw [fh];exact ha)
  simp only [fh] at out
  let O:={x:Rows n p|maximum .absolute x ≤ fitted ν a x}
  let μ:=sample P n
  let X:=lowerTest P A c a d W
  let Y':=upperTest P A c a d W
  have dec:∀x∉E,(x∈X→x∈O)∧(x∈O→x∈Y'):=by
    intro x hx
    exact projected_decision h.weights.1 ep dp du A data.std fac ha (out x hx)
  have sub:X⊆O∪E:=by
    intro x hx;by_cases e:x∈E;exact Or.inr e;exact Or.inl ((dec x e).1 hx)
  have sup:O⊆Y'∪E:=by
    intro x hx;by_cases e:x∈E;exact Or.inr e;exact Or.inl ((dec x e).2 hx)
  have l:μ.real X≤μ.real O+r:=(measureReal_mono sub).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl ee))
  have u:μ.real O≤μ.real Y'+r:=(measureReal_mono sup).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl ee))
  refine ⟨charge,?_⟩
  change μ.real X-a-r≤μ.real O-a ∧ μ.real O-a≤μ.real Y'-a+r
  constructor <;> linarith only [l,u]

end OrdinaryWildThreeHalves.EvenFit
