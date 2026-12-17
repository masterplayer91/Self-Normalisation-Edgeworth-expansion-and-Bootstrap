import SelfNormalized.Section837Precision
import SelfNormalized.Section836Normalize
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
open WildOrthantGeometry (orthant gaussianOrthantMass)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)

def massAt (P : ProbabilityMeasure (Fin p → ℝ)) (J : Finset (Fin p))
    (q : Fin J.card → ℝ) := gaussianOrthantMass
      ((blockPopulation P (ordered J))⁻¹ : Matrix (Fin J.card) (Fin J.card) ℝ) q

theorem gaussian_at (law : dataClass P M κ K) (kp : 0 < κ)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j) (J : Finset (Fin p))
    (q : Fin J.card → ℝ) :
    let S : Matrix (Fin J.card) (Fin p) ℝ := fun i => F (ordered J i)
    ((standardArray p).map S.mulVec).real (orthant q) = massAt P J q := by
  intro S
  have g : S*S.transpose = blockPopulation P (ordered J) := by
    ext i j
    exact fac (ordered J i) (ordered J j)
  exact gaussian_factor_precision S _ g (block_positive P law kp _) q

theorem gaussian_mono (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j)
    (q : Fin J.card → ℝ) (low : ∀ i, t ≤ q i) :
    0 ≤ massAt P J q ∧ massAt P J q ≤ upperIntersection F J t := by
  let S : Matrix (Fin J.card) (Fin p) ℝ := fun i => F (ordered J i)
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure ((standardArray p).map S.mulVec) :=
    isProbabilityMeasure_map (measurable_factor S).aemeasurable
  have e : upperIntersection F J t = massAt P J (fun _ => t) :=
    population_intersection_precision P law kp up F fac J t
  rw [e,←gaussian_at law kp fac J q,←gaussian_at law kp fac J (fun _ => t)]
  refine ⟨measureReal_nonneg,?_⟩
  exact measureReal_mono (μ:=(standardArray p).map S.mulVec)
    (fun _ h i => (low i).trans (h i))

theorem ordered_iff (J : Finset (Fin p)) (f : Fin p → Prop) :
    (∀ i : Fin J.card,f (ordered J i)) ↔ (∀ j ∈ J,f j) := by
  constructor
  · intro h j hj
    have ij : j ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [J.range_orderEmbOfFin rfl]
    obtain ⟨i,rfl⟩ := ij
    exact h i
  exact fun h i => h _ (J.orderEmbOfFin_mem rfl i)
#print axioms gaussian_mono
end OrdinaryWildThreeHalves.Calibration.Endpoints
