import SelfNormalized.Section833Contractions
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


theorem four_shift (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have t : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x+y)]
  have e := pow_le_pow_left₀ (sq_nonneg _) t 2
  linarith only [e,sq_nonneg (x^2-y^2)]

theorem young (a b d : ℝ) : |d*a*b| ≤ a^2+d^2*b^2 := by
  rw [abs_mul,abs_mul]
  linarith only [sq_nonneg (|a|-|d| * |b|),sq_abs a,sq_nonneg a,sq_nonneg (d*b),
    show (|d| * |b|)^2=d^2*b^2 by rw [mul_pow,sq_abs,sq_abs]]

theorem product_cost (a b c d : ℝ) : |d*a*b*c| ≤ a^2+d^2*(b^4+c^4) := by
  have t : (b*c)^2 ≤ b^4+c^4 := by
    nlinarith only [sq_nonneg (b^2-c^2),sq_nonneg (b*c)]
  rw [mul_assoc (d*a)]
  exact (young a (b*c) d).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (sq_nonneg _)))

/-- Telescoping the three factors keeps each sample mean quadratic. -/
theorem cubic_cost (x y z a b c d : ℝ) :
    |d*((x-a)*(y-b)*(z-c)-x*y*z)| ≤
    a^2+b^2+c^2+16*d^2*((x^4+y^4+z^4)+(a^4+b^4+c^4)) := by
  have e : d*((x-a)*(y-b)*(z-c)-x*y*z) =
      -(d*a*y*z + d*b*(x-a)*z + d*c*(x-a)*(y-b)) := by ring
  rw [e,abs_neg]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (product_cost a y z d) (product_cost b (x-a) z d)))
    (product_cost c (x-a) (y-b) d)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (four_shift x a) (sq_nonneg d),
    mul_le_mul_of_nonneg_left (four_shift y b) (sq_nonneg d),
    show 0 ≤ d^2*x^4 by positivity,show 0 ≤ d^2*y^4 by positivity,
    show 0 ≤ d^2*z^4 by positivity,show 0 ≤ d^2*a^4 by positivity,
    show 0 ≤ d^2*b^4 by positivity,show 0 ≤ d^2*c^4 by positivity]

#print axioms cubic_cost

end OrdinaryWildThreeHalves.Calibration
