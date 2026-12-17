import SelfNormalized.Section833Recenter
import SelfNormalized.Section833Match
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


namespace Forms

variable (F : Forms ι α) (L : α → ℝ)

/-- The uncentered Gram coefficient and the centered third-order
coefficient have different roles in the conditional refit. -/
def fitted (τ d : ℝ) (m v : α) :=
  poly τ d (F.quad v) ((F.translate m).cube v) (L v-L m)

def width (τ d : ℝ) (m v : α) :=
  (F.meanCost m + (L m)^2) + (17+9*|τ|)*d^2*
    (expandedU F.envelope L v + expandedU F.envelope L m)

omit [MeasurableSpace α] in
theorem fitted_bound (τ d : ℝ) (m v : α) :
    |F.fitted L τ d m v - raw τ d F.quad F.cube L v| ≤ F.width L τ d m v := by
  let R := F.envelope v
  let S := F.envelope m
  let A := R + L v ^ 4
  let B := S + L m ^ 4
  have rn : 0 ≤ R := (F.bounded v).nonneg
  have sn : 0 ≤ S := (F.bounded m).nonneg
  have ra : R ≤ A := le_add_of_nonneg_right (by positivity)
  have sb : S ≤ B := le_add_of_nonneg_right (by positivity)
  have bn : 0 ≤ B := sn.trans sb
  have cb : |d * ((F.translate m).cube v - F.cube v)| ≤
      F.meanCost m + 16*d^2*(A+B) :=
    (F.centered_cube m v d).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add ra sb) (by positivity)))
  have qb : |d*L m*F.quad v| ≤ L m ^ 2 + d^2*(A+B) :=
    (young (L m) (F.quad v) d).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((F.bounded v).quad.trans
        (ra.trans (le_add_of_nonneg_right bn))) (sq_nonneg _)))
  let q := (L v-L m)*(F.translate m).cube v-L v*F.cube v
  have eb : |q| ≤ 9*(A+B) := by
    have a := ((F.translate m).bounded v).mixed (L v-L m)
    have j := (F.bounded v).mixed (L v)
    refine (abs_sub ..).trans ((add_le_add
      (a.trans (add_le_add (F.shifted m v) (four_shift (L v) (L m)))) j).trans ?_)
    change 8*(R+S) + 8*(L v^4+L m^4) + A ≤ 9*(A+B)
    unfold A B at *
    linarith only [bn]
  have eq : F.fitted L τ d m v - raw τ d F.quad F.cube L v =
      (d*((F.translate m).cube v - F.cube v) - d*L m*F.quad v) + τ*d^2*q := by
    unfold fitted raw poly q
    ring
  rw [eq]
  have tb : |τ*d^2*q| ≤ |τ| * d^2 * (9*(A+B)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
    exact mul_le_mul_of_nonneg_left eb (by positivity)
  refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add cb qb)) tb).trans ?_)
  change _ ≤ (F.meanCost m+L m^2)+(17+9*|τ|)*d^2*(A+B)
  exact le_of_eq (by ring)

#print axioms fitted_bound
end Forms

end OrdinaryWildThreeHalves.Calibration
