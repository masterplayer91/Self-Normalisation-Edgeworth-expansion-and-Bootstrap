import HD44.GradeScale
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
variable {X Y Z W : Fin n → Ω → ℂ} {t : Fin n → Ω → ℝ} {u : Fin n → ℝ}
variable [NeZero n] [NeZero p]

def remainderCost (e B : ℝ) := (exp 4+keepCost)*(unitCost e+1)*factor B^4

/-- The same rate cutoff works for every eligible independent array.
The normalized sixth envelope alone gives the budgets at orders 3, 4, and 5. -/
theorem polarized_rate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : ∀ i, Graded μ (X i) (Y i) (Z i) (W i) (t i) (u i) e)
    (rev : ∀ i, ∀ᵐ x ∂μ, ‖-X i x+Y i x+ -Z i x+W i x‖ ≤ e)
    (bp : 1 ≤ B) (rate : goalRate n p < cutoff e B)
    (six : (∑ i, u i^6) ≤ B^6 * ((n:ℝ)*mu n p^6)) :
    let A := fun i => a2 μ (X i) (Y i)
    let B₃ := fun i => a3 μ (X i) (Y i) (Z i)
    let C := fun i => a4 μ (X i) (Y i) (Z i) (W i)
    ‖(average μ X Y Z W + average μ (-X) Y (-Z) W)/2 - evenJet A B₃ C‖ ≤
      exp (∑ i,A i).re * (remainderCost e B * goalRate n p) := by
  intro A B₃ C
  obtain ⟨a,b⟩ := scales bp six
  obtain ⟨ru,hu⟩ := below bp rate six
  have rp : 0 < factor B*eps n p :=
    mul_pos (by have bn := zero_lt_one.trans_le bp;unfold factor;positivity) eps_pos
  have g := polarized μ row rev rp ru a b hu
  have t : (∑ i,u i^6) ≤ (factor B*eps n p)^4 := by
    linarith only [b,show 0 ≤ ∑ i,u i^6 by positivity]
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left t (nnCost e)) le_rfl)
    (by unfold keepCost;positivity : 0 ≤ exp 4+keepCost)).trans_eq ?_
  rw [mul_pow,rate_eq,remainderCost]
  ring

end Weighted

end Cubic
end Uniform
end HD44.Six
