import ShortCenterWalk
import ShortGaussDefs
/-! The clipped row chart in the space of short Gaussian shifts. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

open RowCoefficient
open scoped ContDiff

def e (i : Fin r) (j : Fin p) : E r p := Pi.single i (0, Pi.single j 1)
def dir (v : E r p) (F : E r p → ℝ) (z : E r p) := fderiv ℝ F z v
def dirs (F : E r p → ℝ) : List (E r p) → E r p → ℝ
  | [] => F
  | v::vs => dir v (dirs F vs)
def zclip (n : ℕ) (x : Rows r p) (S : Finset (Fin r)) : E r p :=
  ∑ i ∈ S, stepSize n • (Pi.single i (1, cutVec (√(n:ℝ)) (x i)) : E r p)
def J (F : E r p → ℝ) (n : ℕ) : Jet r p := fun D S x =>
  dirs F (D.map fun a => e a.1 a.2) (zclip n x S)

end SelfNormalized.FixedEndpoint.Short
