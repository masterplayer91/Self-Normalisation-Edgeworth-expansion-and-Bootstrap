import HD44.GradeProduct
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


variable {ι : Type} [Fintype ι]

def k2 (A C : ι → ℂ) := ∑ i,h2 (A i) (C i)
def k3 (A B D : ι → ℂ) := ∑ i,h3 (A i) (B i) (D i)
def approx (A B C D : ι → ℂ) :=
  Complex.exp (∑ i,A i) * keep (∑ i,B i) (k2 A C) (k3 A B D)

theorem rowSum (F A B C D : ι → ℂ) (t e : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (tu : ∀ i, t i ≤ 1)
    (h2' : ∀ i, ‖A i‖ ≤ t i^2) (h3' : ∀ i, ‖B i‖ ≤ t i^3)
    (h4' : ∀ i, ‖C i‖ ≤ t i^4) (h5' : ∀ i, ‖D i‖ ≤ t i^5)
    (he : ∀ i, ‖F i-(1+A i+B i+C i+D i)‖ ≤ e i) :
    ∑ i,‖defect (F i) (A i) (B i) (C i) (D i)‖ ≤
    exp 1*((∑ i,e i)+rowConstant*(∑ i,t i^6)) := by
  rw [mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => row_error (ht i) (tu i) (h2' i) (h3' i) (h4' i) (h5' i) (he i)

/-- The weighted expansion before the Gaussian factor is removed. Only sums
of absolute row errors enter. No logarithm or lower bound on a row transform. -/
theorem third_grade (F A B C D : ι → ℂ)
    (rn : 0 ≤ r) (ru : r ≤ 1)
    (hb : ∑ i, ‖B i‖ ≤ r)
    (hc : ∑ i, ‖h2 (A i) (C i)‖ ≤ r^2)
    (hd : ∑ i, ‖h3 (A i) (B i) (D i)‖ ≤ r^3)
    (he : ∑ i, ‖defect (F i) (A i) (B i) (C i) (D i)‖ ≤ e) :
    ‖(∏ i,F i) - approx A B C D‖ ≤
      exp (∑ i,A i).re * (exp (r+r^2+r^3+e)*e + keepCost*r^4) := by
  let H := fun i => rowH (A i) (B i) (C i) (D i)
  let R := fun i => defect (F i) (A i) (B i) (C i) (D i)
  have eq : ∑ i,H i = (∑ i,B i)+k2 A C+k3 A B D := by
    simp only [H,rowH,sum_add_distrib,k2,k3]
  have gg := grade_three rn ru ((norm_sum_le _ _).trans hb)
    ((norm_sum_le _ _).trans hc) ((norm_sum_le _ _).trans hd)
  have hz : ∑ i,(‖H i‖+‖R i‖) ≤ r+r^2+r^3+e := by
    rw [sum_add_distrib]
    refine add_le_add ?_ he
    refine le_trans ?_ (add_le_add (add_le_add hb hc) hd)
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun i _ => (norm_add_le ..).trans
      (add_le_add (norm_add_le ..) le_rfl)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (∑ i,A i)*Complex.exp (∑ i,H i)) _).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact (sum_expansion F A B C D).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (exp_le_exp.mpr hz) he (by positivity) (exp_pos _).le) (exp_pos _).le)
  · rw [approx,←mul_sub,norm_mul,Complex.norm_exp,eq]
    exact mul_le_mul_of_nonneg_left gg (exp_pos _).le

end Weighted

end Cubic
end Uniform
end HD44.Six
