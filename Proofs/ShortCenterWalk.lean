import BlockPointwise

/-! One compensated replacement at a time on a list of distinct row indices. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

abbrev Jet (r p : ℕ) :=
  List (Fin r × Fin p) → Finset (Fin r) → Rows r p → ℝ

def walk (J : Jet r p) (h : ℝ) (x : Rows r p) :
    List (Fin r) → List (Fin r × Fin p) → Finset (Fin r) → ℝ
  | [], D, S => J D S x
  | i::is, D, S =>
    walk J h x is D (insert i S) - walk J h x is D S -
      h * ∑ l, x i l * walk J h x is ((i,l)::D) S

def normalized (J : Jet r p) (n : ℕ) (x : Rows r p) :=
  (n.choose r:ℝ) * walk J (stepSize n) x (univ : Finset (Fin r)).toList [] ∅

structure Bounded (J : Jet r p) : Prop where
  measurable : ∀ D S, Measurable (J D S)
  bound : ∀ D S, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |J D S x| ≤ K
  depends : ∀ D S x y, (∀ i ∈ S, x i = y i) → J D S x = J D S y

end SelfNormalized.FixedEndpoint.Short
