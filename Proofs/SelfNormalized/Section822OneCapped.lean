import SelfNormalized.Section821OneEnvelope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η:ℝ}


variable [NeZero p]

def outerVal4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) :=
  fullFormula P A x (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x))

def innerVal4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) :=
  noiseFormula P A x w (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))

def early4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=below s (topRadius n p L) (OrdinaryWildThreeHalves.score x) (outerVal4 P A s L x)
def late4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=above s (topRadius n p L) (OrdinaryWildThreeHalves.score x) (outerVal4 P A s L x)

def certain4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal4 P A s L x w) + W (x,w) < early4 P A s L x}

def possible4 (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal4 P A s L x w) ≤ late4 P A s L x + W (x,w)}

end OrdinaryWildThreeHalves.EvenFit.One
