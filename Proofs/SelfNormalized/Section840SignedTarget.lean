import SelfNormalized.Section840SignedDensity
import SelfNormalized.Section839TailFouOrthant
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Section811
open WildOrthantGeometry (orthant)
def tiltOrthant (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p) (A:Fin k→Vec p)
    (s:ℝ) (h:Vec p→ℝ) (v:ℝ≥0) (q:Vec k):=
  ∫y in orthant q,smDens (fitStd p) (scoreDensity n P J (fitDual P J A) s h)
      (fitFactor A) v y

end OrdinaryWildThreeHalves.EvenFit.Signed
