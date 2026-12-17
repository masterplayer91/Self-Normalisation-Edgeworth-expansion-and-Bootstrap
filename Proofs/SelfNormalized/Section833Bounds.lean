import SelfNormalized.Section833Contractions
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- Fourth power envelope of the two scalar contractions. -/
structure Bound (q c r : ℝ) : Prop where
  nonneg : 0 ≤ r
  quad : q^2 ≤ r
  cube : c^4 ≤ r^3

variable {q c r : ℝ}

def localC (d c r : ℝ) := if d^4*r ≤ 1 then c else 0
def row (d q c r : ℝ) := q + d*localC d c r

theorem fourth_order {a b : ℝ} (h : a^4 ≤ b^4) (bn : 0 ≤ b) : |a| ≤ b := by
  by_contra! g
  have := pow_lt_pow_left₀ g bn (show (4:ℕ) ≠ 0 by decide)
  rw [Even.pow_abs (by decide : Even (4:ℕ))] at this
  exact not_lt.mpr h this

theorem Bound.trunc_sq (h : Bound q c r) (d : ℝ) : (d*localC d c r)^2 ≤ r := by
  have rn := h.nonneg
  unfold localC
  split_ifs with ok
  · have e : (d*c)^4 ≤ r^2 := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h.cube (show 0 ≤ d^4 by positivity)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right ok (sq_nonneg r)]
    have g : ((d*c)^2)^2 ≤ r^2 := by convert e using 1; ring
    exact (le_abs_self _).trans ((sq_le_sq.mp g).trans_eq (abs_of_nonneg rn))
  simpa using rn

theorem Bound.row_sq (h : Bound q c r) (d : ℝ) : row d q c r ^ 2 ≤ 4*r := by
  unfold row
  linarith only [h.quad,h.trunc_sq d,sq_nonneg (q-d*localC d c r)]

theorem Bound.remove (h : Bound q c r) (d : ℝ) : |q+d*c-row d q c r| ≤ d^2*r := by
  have rn := h.nonneg
  unfold row localC
  split_ifs with ok
  · rw [sub_self,abs_zero];positivity
  rw [mul_zero,add_zero,add_sub_cancel_left,abs_mul]
  have a : |c| ≤ |d| * r := by
    refine fourth_order (h.cube.trans ?_) (by positivity)
    rw [mul_pow,Even.pow_abs (by decide : Even (4:ℕ))]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge ok) (pow_nonneg rn 3)]
  exact (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans_eq (by rw [←mul_assoc,←sq,sq_abs])

theorem Bound.mixed (h : Bound q c r) (x : ℝ) : |x*c| ≤ r+x^4 := by
  have rn := h.nonneg
  apply fourth_order _ (by positivity)
  rw [mul_pow]
  have a := mul_le_mul_of_nonneg_left h.cube (show 0 ≤ x^4 by positivity)
  refine a.trans ?_
  have t : r ≤ r + x^4 := le_add_of_nonneg_right (by positivity)
  have b : x^4 ≤ r+x^4 := le_add_of_nonneg_left rn
  exact (mul_le_mul b (pow_le_pow_left₀ rn t 3) (by positivity) (by positivity)).trans_eq (by ring)

theorem Bound.linear_mixed (h : Bound q c r) (x d : ℝ) :
    |x * (row d q c r - q)| ≤ |d| * (r+x^4) := by
  have rn := h.nonneg
  unfold row localC
  rw [add_sub_cancel_left, mul_left_comm,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs
  · exact h.mixed x
  · rw [mul_zero,abs_zero];positivity

#print axioms Bound.remove

end OrdinaryWildThreeHalves.Calibration
