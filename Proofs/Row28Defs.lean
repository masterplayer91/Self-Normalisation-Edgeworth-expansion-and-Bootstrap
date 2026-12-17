import Row28Quadrature
import ShortCenterSelected
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def v28 (x : Rows r p) (i : Fin r) : E r p := Pi.single i (1,x i)
def d28 (d : Rows r p) (i : Fin r) : E r p := Pi.single i (0,d i)
def delta28 (n : ℕ) (x : Rows r p) : Rows r p :=
  fun i => (stepSize n)⁻¹ • (clip n x i - x i)

def lam (a : Slot28) : ℝ := if a.1 then a.2.val else 0
def fac28 (a : Slot28) : ℝ := if a.1 then 2*(1-a.2.val) else 2
def coeff28 (l : List (Fin r)) (w : Choices r) : ℝ := (l.map fun i => fac28 (w i)).prod
def pos28 (l : List (Fin r)) (x : Rows r p) (w : Choices r) : E r p :=
  fun i => if i ∈ l then lam (w i) • ((1:ℝ),x i) else 0
def vs28 (l : List (Fin r)) (x d : Rows r p) (w : Choices r) : List (E r p) :=
  l.flatMap fun i => if (w i).1 then [v28 x i,v28 x i] else [d28 d i]

def curve28 (F : E r p → ℝ) (l : List (Fin r)) (x d : Rows r p) (w : Choices r)
    (t : ℝ) := coeff28 l w * dirs F (vs28 l x d w) (t • pos28 l x w)

end SelfNormalized.FixedEndpoint.Short
