import LateUniform28
import MixR28Early
import Row28Local
import Corollary26Checked
/-! Disjoint estimates for early and late prefixes pay for all mixed differences. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Matrix ContDiff
variable {p n s k : ℕ} {C D q M b ρ L κ K : ℝ}

theorem retained28 (s p : ℕ) (ss : 3 ≤ s) (hp : 0 < p) (q3 : 3 ≤ q)
    (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (horizontal : Horizontal p s) (noise : Desmooth28 p s q M b ρ) :
    ∀ᶠ L : ℝ in atTop, RetainedEstimate Shield.denom L p s q M κ K b ρ := by
  filter_upwards [late28 (κ:=κ) (K:=K) p s hp q3 m0 bp r0 r1 horizontal noise] with L late
  exact retained_of_approx ss q3 m0 (early_of_horizontal p s q3 m0 kp Kp horizontal L b ρ) late

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.retained28
#print axioms SelfNormalized.FixedEndpoint.Short.pointwise
