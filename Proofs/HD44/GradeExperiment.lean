import HD44.GradeAverages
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

/-- The product transform evaluated at actual independent row variables.
The budget is the sum of the sixth moments of their dominating scales. -/
theorem transform_expansion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (row : ∀ i, Graded μ (X i) (Y i) (Z i) (W i) (t i) (u i) e)
    (rn : 0 ≤ r) (ru : r ≤ 1)
    (g₁ : 8*(∑ i,u i^3) ≤ r) (g₂ : 32*(∑ i,u i^4) ≤ r^2)
    (g₃ : 64*(∑ i,u i^5) ≤ r^3) :
    let A := fun i => a2 μ (X i) (Y i)
    let B := fun i => a3 μ (X i) (Y i) (Z i)
    let C := fun i => a4 μ (X i) (Y i) (Z i) (W i)
    let D := fun i => a5 μ (X i) (Y i) (Z i) (W i)
    let h := unitCost e * (∑ i,u i^6)
    ‖(∫ w : ι → Ω, Complex.exp (∑ i,(X i (w i)+Y i (w i)+Z i (w i)+W i (w i)))
      ∂Measure.pi (fun _ => μ)) - approx A B C D‖ ≤
      exp (∑ i,A i).re * (exp (r+r^2+r^3+h)*h + keepCost*r^4) := by
  intro A B C D h
  have f := fun i => (row i).local_bounds
  simp_rw [Complex.exp_sum]
  let ms : ∀ _ : ι, MeasureSpace Ω := fun _ => ⟨μ⟩
  have fact := @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => Ω)
    (fun i x => Complex.exp (X i x+Y i x+Z i x+W i x)) ms
    (fun _ => inferInstanceAs (SigmaFinite μ))
  change (∫ w : ι → Ω,∏ i,Complex.exp (X i (w i)+Y i (w i)+Z i (w i)+W i (w i))
    ∂Measure.pi (fun _ => μ)) = ∏ i,transform μ (X i) (Y i) (Z i) (W i) at fact
  rw [fact]
  refine third_grade _ _ _ _ _ rn ru ?_ ?_ ?_ ?_
  · rw [mul_sum] at g₁
    exact (sum_le_sum fun i _ => (f i).1).trans g₁
  · rw [mul_sum] at g₂
    exact (sum_le_sum fun i _ => (f i).2.1).trans g₂
  · rw [mul_sum] at g₃
    exact (sum_le_sum fun i _ => (f i).2.2.1).trans g₃
  · unfold h
    rw [mul_sum]
    exact sum_le_sum fun i _ => (f i).2.2.2

theorem grade_cost {h : ℝ} (rn : 0 ≤ r) (ru : r ≤ 1) (hp : 0 ≤ h) (hu : h ≤ 1) :
    exp (r+r^2+r^3+h)*h + keepCost*r^4 ≤ (exp 4+keepCost)*(h+r^4) := by
  have bp : 0 ≤ keepCost := by unfold keepCost;positivity
  have ee := exp_le_exp.mpr (show r+r^2+r^3+h ≤ 4 by
    linarith [pow_le_of_le_one rn ru (show (2:ℕ) ≠ 0 by decide),
      pow_le_of_le_one rn ru (show (3:ℕ) ≠ 0 by decide)])
  linarith only [mul_le_mul_of_nonneg_right ee hp, mul_nonneg bp hp,
    mul_nonneg (exp_pos 4).le (pow_nonneg rn 4)]

end Weighted

end Cubic
end Uniform
end HD44.Six
