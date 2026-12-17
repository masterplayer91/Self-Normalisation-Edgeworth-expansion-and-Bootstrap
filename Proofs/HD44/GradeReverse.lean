import HD44.GradeInterpolation
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open scoped Classical
namespace Weighted
variable {a b c d f z : ℂ} {r e : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] {X Y Z W : ι → Ω → ℂ} {t : ι → Ω → ℝ} {u : ι → ℝ}

def average (μ : Measure Ω) (X Y Z W : ι → Ω → ℂ) :=
  ∫ w : ι → Ω, Complex.exp (∑ i,(X i (w i)+Y i (w i)+Z i (w i)+W i (w i)))
      ∂Measure.pi (fun _ => μ)

/-- Parity applies to the polarized transform. The signs of both odd
weights reverse, with no hypothesis of symmetry on the row distribution. -/
theorem polarized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : ∀ i, Graded μ (X i) (Y i) (Z i) (W i) (t i) (u i) e)
    (rev : ∀ i, ∀ᵐ x ∂μ, ‖-X i x+Y i x+ -Z i x+W i x‖ ≤ e)
    (rp : 0 < r) (ru : r ≤ 1)
    (a : 128*(∑ i, u i^3) ≤ r) (b : 128*(∑ i, u i^6) ≤ r^4)
    (hu : unitCost e * (∑ i,u i^6) ≤ 1) :
    let A := fun i => a2 μ (X i) (Y i)
    let B := fun i => a3 μ (X i) (Y i) (Z i)
    let C := fun i => a4 μ (X i) (Y i) (Z i) (W i)
    ‖(average μ X Y Z W + average μ (-X) Y (-Z) W)/2 - evenJet A B C‖ ≤
      exp (∑ i,A i).re * ((exp 4+keepCost)*(unitCost e * (∑ i,u i^6) + r^4)) := by
  intro A B C
  let D := fun i => a5 μ (X i) (Y i) (Z i) (W i)
  obtain ⟨g₁,g₂,g₃⟩ := mixed_size (fun i => (row i).rp.le) rp a b
  have left := transform_expansion μ row rp.le ru g₁ g₂ g₃
  have right := transform_expansion μ (X:=-X) (Z:=-Z)
    (fun i => reverse_row (row i) (rev i)) rp.le ru g₁ g₂ g₃
  have sym := fun i => symbol_reversal μ (X i) (Y i) (Z i) (W i)
  have h₂ : (fun i => a2 μ ((-X) i) (Y i)) = A := funext fun i => (sym i).1
  have h₃ : (fun i => a3 μ ((-X) i) (Y i) ((-Z) i)) = -B := funext fun i => (sym i).2.1
  have h₄ : (fun i => a4 μ ((-X) i) (Y i) ((-Z) i) (W i)) = C :=
    funext fun i => (sym i).2.2.1
  have h₅ : (fun i => a5 μ ((-X) i) (Y i) ((-Z) i) (W i)) = -D :=
    funext fun i => (sym i).2.2.2
  dsimp only at right
  rw [h₂,h₃,h₄,h₅] at right
  rw [←pair_cancel A B C D]
  have nn : 0 ≤ unitCost e * (∑ i,u i^6) := by
    unfold unitCost price rowConstant
    positivity
  exact (pair_error _ _ _ _ left right).trans
    (mul_le_mul_of_nonneg_left (grade_cost rp.le ru nn hu) (exp_pos _).le)

end Weighted

end Cubic
end Uniform
end HD44.Six
