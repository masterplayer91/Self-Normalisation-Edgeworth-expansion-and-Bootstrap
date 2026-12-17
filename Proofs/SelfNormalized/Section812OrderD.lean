/-
  §8.12 with the order-`d` Edgeworth weight: the higher-order part.
  * `highCorr d A R t = ∫_{gaussVec ∈ [t,∞)} (edgeρd − edgeρ)` (the degree `2..d` terms of `P_d`);
  * `edge_split_d`: `∫_{orthant} edgeρd = P(orthant) + edgeCorr + highCorr`.
-/
import SelfNormalized.Section812Weight
import SelfNormalized.Section811OrderDLift

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

/-- The higher-order (degree `2..d`) Edgeworth mass of an orthant. -/
def highCorr (ν : ProbabilityMeasure ℝ) (d : ℕ) {k n : ℕ} (A R : Fin k → Vec n) (t : Fin k → ℝ) : ℝ :=
  ∫ x in gaussVec ν A R ⁻¹' orthant t, (edgeρd ν d x - edgeρ ν x)
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

theorem edge_split_d (ν : ProbabilityMeasure ℝ) (d : ℕ) {k n : ℕ} (A R : Fin k → Vec n)
    (t : Fin k → ℝ) :
    ∫ x in gaussVec ν A R ⁻¹' orthant t, edgeρd ν d x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {x | ∀ j, t j ≤ gaussVec ν A R x j} +
        edgeCorr (fun i j => A j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * R j i)
          (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
            (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * R j i) (edgeκ ν) t +
        highCorr ν d A R t := by
  rw [← edge_split ν A R t, highCorr]
  have h1 : Integrable (edgeρd ν d) (Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)) := edgeρd_integrable d
  have h2 : Integrable (edgeρ ν) (Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)) := edgeρ_integrable
  rw [integral_sub h1.integrableOn h2.integrableOn]
  ring

end Section811
end OrdinaryWildThreeHalves
