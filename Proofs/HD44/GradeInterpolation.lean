import HD44.GradeParity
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

theorem mixed_size (un : ∀ i, 0 ≤ u i) (rp : 0 < r)
    (a : 128*(∑ i, u i^3) ≤ r) (b : 128*(∑ i, u i^6) ≤ r^4) :
    8*(∑ i, u i^3) ≤ r ∧ 32*(∑ i,u i^4) ≤ r^2 ∧ 64*(∑ i,u i^5) ≤ r^3 := by
  have h : ∀ i, u i^4*r^2 ≤ u i^3*r^3 + u i^6 ∧
      u i^5*r ≤ u i^3*r^3 + u i^6 := by
    intro i
    have n := un i
    rcases le_total (u i) r with l | l
    · constructor
      · exact (show u i^4*r^2 ≤ u i^3*r^3 by
          linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ u i^3*r^2)]).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (show u i^5*r ≤ u i^3*r^3 by
          linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n l 2)
            (by positivity : 0 ≤ u i^3*r)]).trans (le_add_of_nonneg_right (by positivity))
    · constructor
      · exact (show u i^4*r^2 ≤ u i^6 by
          linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le l 2)
            (by positivity : 0 ≤ u i^4)]).trans (le_add_of_nonneg_left (by positivity))
      · exact (show u i^5*r ≤ u i^6 by
          linarith only [mul_le_mul_of_nonneg_left l
            (by positivity : 0 ≤ u i^5)]).trans (le_add_of_nonneg_left (by positivity))
  have l₁ := sum_le_sum (s:=univ) (fun i _ => (h i).1)
  have l₂ := sum_le_sum (s:=univ) (fun i _ => (h i).2)
  simp only [sum_add_distrib,←sum_mul] at l₁ l₂
  have d := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ r^3)
  refine ⟨by linarith only [a,rp],?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
    linarith only [l₁,d,b,show 0 ≤ r^4 by positivity]
  · apply le_of_mul_le_mul_right _ rp
    linarith only [l₂,d,b]

end Weighted

end Cubic
end Uniform
end HD44.Six
