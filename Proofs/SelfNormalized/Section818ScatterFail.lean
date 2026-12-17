import SelfNormalized.Section818ScatterMGDef
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

def failure (d:Vec n) (t:ℝ) := {w:Vec n|t*√(1+V d w)≤U d w ∧ U d w-t/2*V d w≤t ∧ 0≤1+V d w}

end Scatter

end OrdinaryWildThreeHalves.EvenFit
