import MixSplitFinal
import MixSmoothRows
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

open ShiftedInversion (V)

def inject (n : ℕ) (y : V (p+p)) : State p :=
  ((fun j => y (Fin.castAdd p j)), (fun j => stepSize n * y (Fin.natAdd p j)))

theorem inject_meas (n : ℕ) : Measurable (inject (p:=p) n) := by
  unfold inject
  fun_prop

abbrev goodRows (P : RowLaw p) (L : ℝ) (m : ℕ) :=
  Measure.pi (fun _ : Fin m => boundedLaw P L)

def offsetPart (P : RowLaw p) (L : ℝ) (n : ℕ) : State p :=
  ((fun j => stepSize n * Smooth.center (boundedLaw P L) (Fin.castAdd p j)),
   (fun j => (stepSize n)^2 * (1 + Smooth.center (boundedLaw P L) (Fin.natAdd p j))))

end SelfNormalized.FixedEndpoint.Mixed
