import CurveModel
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff

abbrev E (r p : ℕ) := Fin r → ℝ × Vec p

variable {r p : ℕ}

def U : Set (E r p) :=
  {u | 1/4 < 1 - ∑ i, (u i).1 ^ 2 ∧ ∀ i j, |(u i).2 j| < 2}

def H (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (u : E r p) : ℝ :=
  gaussianBoundary A B (Sum.elim
    (fun j => (∑ i, (u i).2 j) / √(1 - ∑ i, (u i).1 ^ 2))
    (fun j => (∑ i, (u i).2 j ^ 2) / (1 - ∑ i, (u i).1 ^ 2)))

theorem isOpen_U : IsOpen (U (r:=r) (p:=p)) := by
  unfold U
  rw [Set.setOf_and]
  apply IsOpen.inter
  · exact isOpen_lt (f:=fun _ => (1:ℝ)/4) (g:=fun u : E r p => 1 - ∑ i, (u i).1 ^ 2)
      continuous_const (by fun_prop)
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (f:=fun u : E r p => |(u i).2 j|) (g:=fun _ => 2) (by fun_prop) continuous_const

end SelfNormalized.FixedEndpoint.Short
