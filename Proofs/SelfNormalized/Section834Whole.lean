import SelfNormalized.Section834Coverage
import SelfNormalized.Section834Tangent
import SelfNormalized.Section834Pass
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [IsProbabilityMeasure μ] {v e : ℝ}

/-- Charge an exceptional multiplier draw only once, at the level of the
probability of the maximum. The two patterns can have separate sieve data. -/
structure Sides {p : ℕ} (μ : Measure α) (H : Set α) (v e : ℝ) where
  lo : α → Finset (Fin p)
  hi : α → Finset (Fin p)
  E : Set α
  left : allBelow lo ⊆ H ∪ E
  right : H ⊆ allBelow hi ∪ E
  b : ℝ
  prob : μ.real E ≤ b
  small : Cells μ lo v (e-b)
  large : Cells μ hi v (e-b)

theorem Sides.bound {H : Set α} (s : Sides (p:=p) μ H v e) : |μ.real H-v| ≤ e := by
  have h := (measureReal_mono (μ:=μ) s.left).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl s.prob))
  have j := (measureReal_mono (μ:=μ) s.right).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl s.prob))
  exact abs_le.mpr ⟨by linarith only [h,(abs_le.mp s.small.bound).1],
    by linarith only [j,(abs_le.mp s.large.bound).2]⟩

def between (S : Fin p → ℝ) (r : ℝ) (A : Fin p → ℝ) (d : Fin p → ℝ) :=
  ∀ j, (r+d j ≤ A j → r < S j) ∧ (r < S j → r-d j ≤ A j)

/-- Explicit conversion from simultaneous coordinate brackets to a
single exceptional event. For weak no-exceedance events the input
uses a strict margin on the upper threshold. -/
theorem below_sandwich {H : Set α} {E : Set α} {r : ℝ}
    {S A : α → Fin p → ℝ} {d : Fin p → ℝ}
    (meaning : ∀ w, w ∈ H ↔ ∀ j, S w j ≤ r)
    (b : ∀ w ∉ E, between (S w) r (A w) d) :
    allBelow (fun w => univ.filter fun j => r-d j ≤ A w j) ⊆ H ∪ E ∧
    H ⊆ allBelow (fun w => univ.filter fun j => r+d j ≤ A w j) ∪ E := by
  constructor
  · intro w h
    by_cases k : w ∈ E
    · exact Or.inr k
    left
    apply (meaning w).mpr
    intro j
    refine le_of_not_gt fun y => ?_
    have i : j ∈ univ.filter (fun l => r-d l ≤ A w l) :=
      mem_filter.mpr ⟨mem_univ _,(b w k j).2 y⟩
    change univ.filter (fun l => r-d l ≤ A w l) = ∅ at h
    rw [h] at i
    simp at i
  · intro w h
    by_cases k : w ∈ E
    · exact Or.inr k
    left
    apply filter_eq_empty_iff.mpr
    intro j _
    exact fun h' => (not_lt.mpr ((meaning w).mp h j)) ((b w k j).1 h')

#print axioms Sides.bound
#print axioms below_sandwich
end OrdinaryWildThreeHalves.Calibration.Endpoints
