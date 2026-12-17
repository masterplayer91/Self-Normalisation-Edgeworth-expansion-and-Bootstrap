import SelfNormalized.Section826WeightJet
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 250000
variable {n p m k : ℕ} {a H : ℝ}

open scoped ContDiff Topology

/-- Partial Fourier transform of the moving rectangle with cutoff χ and
numerator multiplier w. The half-widths need not be smooth off the cutoff. -/
def movingProfile (ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ))
    (χ : (degreeSlots p 2 → ℝ) → ℝ) (w : (degreeSlots p 1 → ℝ) → ℂ)
    (z : RankPlane p) : ℂ :=
  (χ z.2 : ℂ) * w z.1 *
    (∫ u in Icc (-(ψ z.2)) (ψ z.2), Complex.exp (-(↑(∑ i, z.1 i * u i) * Complex.I)))

variable {ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ)}
    {χ : (degreeSlots p 2 → ℝ) → ℝ} {w : (degreeSlots p 1 → ℝ) → ℂ}
    {K O : Set (degreeSlots p 2 → ℝ)} {D : ℝ}

/-- Uniform controls through order n, stated on a neighborhood of the
cutoff support. Derivative bounds are needed only inside K. -/
structure WidthControl (n : ℕ) (D : ℝ) (K O : Set (degreeSlots p 2 → ℝ))
    (ψ : (degreeSlots p 2 → ℝ) → (degreeSlots p 1 → ℝ))
    (χ : (degreeSlots p 2 → ℝ) → ℝ) : Prop where
  one : 1 ≤ D
  compact : IsCompact K
  opened : IsOpen O
  sub : K ⊆ O
  zero : ∀ x, x ∉ K → χ x = 0
  positive : ∀ x ∈ K, ∀ i, 0 ≤ ψ x i
  cutoff : ContDiffOn ℝ n χ O
  width : ∀ i, ContDiffOn ℝ n (fun y => ψ y i) O
  cutBound : ∀ x ∈ K, ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j χ x‖ ≤ D
  widthBound : ∀ x ∈ K, ∀ i, ∀ j : ℕ, j ≤ n →
    ‖iteratedFDeriv ℝ j (fun y => ψ y i) x‖ ≤ D

theorem WidthControl.factor (h : WidthControl n D K O ψ χ) (w : (degreeSlots p 1 → ℝ) → ℂ) :
    movingProfile ψ χ w = fun z =>
      (χ z.2 : ℂ) * w z.1 * ∏ i, segmentProfile (z.1 i) (ψ z.2 i) := by
  funext z
  by_cases mem : z.2 ∈ K
  · rw [movingProfile, moving_integral_factor _ _ (h.positive _ mem)]
  simp [movingProfile, h.zero _ mem]


#print axioms WidthControl.factor

end SelfNormalized.TwoRunBounds
end
