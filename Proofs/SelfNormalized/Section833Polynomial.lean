import SelfNormalized.Section833Bounds
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- For a frozen threshold, q is the Gram contraction, c the cubic
contraction and l the linear functional from the common displacement.
The scalar tau is the fourth moment of the wild weight. -/
def poly (τ d q c l : ℝ) := q + d*(c+l*q + τ*(d*l)*c)
def factor (τ : ℝ) := 2+|τ|
def clip (v : ℝ) := if |v| ≤ 1 then v else 0
def adjusted (τ d q c l : ℝ) := (c+l*q + τ*clip (d*l)*c)/factor τ

theorem factor_pos (τ : ℝ) : 0 < factor τ := by unfold factor;positivity
theorem clip_le (v : ℝ) : |clip v| ≤ 1 := by
  unfold clip
  split_ifs with h
  · exact h
  simp

variable {q c u : ℝ}

theorem Bound.augmented (h : Bound q c u) (τ d l : ℝ) :
    Bound (q/factor τ) (adjusted τ d q c l) (u+l^4) := by
  let r := u+l^4
  have rn : 0 ≤ r := add_nonneg h.nonneg (by positivity)
  have u1 : u ≤ r := le_add_of_nonneg_right (by positivity)
  have v1 : l^4 ≤ r := le_add_of_nonneg_left h.nonneg
  have a : c^4 ≤ r^3 := h.cube.trans (pow_le_pow_left₀ h.nonneg u1 _)
  have b : (l*q)^4 ≤ r^3 := by
    have t := mul_le_mul v1 (pow_le_pow_left₀ (sq_nonneg _) (h.quad.trans u1) 2)
      (by positivity) rn
    convert t using 1 <;> ring
  let m := max |c| |l*q|
  have mn : 0 ≤ m := (abs_nonneg _).trans (le_max_left ..)
  have m4 : m^4 ≤ r^3 := by
    unfold m
    rcases max_choice |c| |l*q| with eq|eq <;>
      rw [eq,Even.pow_abs (by decide : Even (4:ℕ))] <;> assumption
  have tp := factor_pos τ
  have tn : 1 ≤ factor τ := by unfold factor;linarith [abs_nonneg τ]
  have cq : |q/factor τ| ≤ |q| := by
    rw [abs_div,abs_of_pos tp]
    exact div_le_self (abs_nonneg _) tn
  refine ⟨rn,(sq_le_sq.mpr cq).trans (h.quad.trans u1),?_⟩
  have cm : |c| ≤ m := le_max_left ..
  have qm : |l*q| ≤ m := le_max_right ..
  have t : |τ*clip (d*l)*c| ≤ |τ| * m := by
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (clip_le _)).trans cm) (abs_nonneg _)
  have w : |adjusted τ d q c l| ≤ m := by
    rw [adjusted,abs_div,abs_of_pos tp,div_le_iff₀ tp]
    refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add cm qm)) t).trans ?_)
    unfold factor
    exact le_of_eq (by ring)
  simpa only [Even.pow_abs (by decide : Even (4:ℕ))] using
    (pow_le_pow_left₀ (abs_nonneg _) w 4).trans m4

theorem Bound.exact_row (h : Bound q c u) (τ d l : ℝ)
    (ok : d^4*(u+l^4) ≤ 1) :
    factor τ * row d (q/factor τ) (adjusted τ d q c l) (u+l^4) = poly τ d q c l := by
  have a : |d*l| ≤ 1 := by
    apply fourth_order _ zero_le_one
    rw [mul_pow,one_pow]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.nonneg) (by positivity)).trans ok
  have tp := (factor_pos τ).ne'
  unfold row localC adjusted clip poly
  rw [if_pos ok,if_pos a]
  field_simp

/-- Difference from the *untruncated* Gaussian plus cubic leading expression.
This bound includes the multiplier fourth moment on every row, even a failed row. -/
theorem Bound.centering (h : Bound q c u) (τ d l : ℝ) :
    |q + d*(c+l*q) - factor τ*row d (q/factor τ) (adjusted τ d q c l) (u+l^4)| ≤
      (factor τ + |τ|)*d^2*(u+l^4) := by
  let k := factor τ
  let g := adjusted τ d q c l
  have rn := h.nonneg
  have kp := factor_pos τ
  have tail := mul_le_mul_of_nonneg_left ((h.augmented τ d l).remove d) kp.le
  rw [←abs_of_pos kp,←abs_mul] at tail
  have a : |clip (d*l)*c| ≤ |d| * (u+l^4) := by
    unfold clip
    split_ifs
    · rw [mul_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_left (h.mixed l) (abs_nonneg _)
    rw [zero_mul,abs_zero];positivity
  have b : |d*τ*(clip (d*l)*c)| ≤ |τ| *d^2*(u+l^4) := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
    rw [←sq_abs d]
    ring
  let m := factor τ*(q/factor τ+d*g)
  have e : m = q+d*(c+l*q)+d*τ*(clip (d*l)*c) := by
    unfold m g adjusted
    field_simp
    <;> ring
  have f : |q+d*(c+l*q)-m| ≤ |τ| *d^2*(u+l^4) := by
    rw [e,sub_add_cancel_left,abs_neg]
    exact b
  have y := (abs_sub_le (q+d*(c+l*q)) m (factor τ*row d (q/factor τ) g (u+l^4)))
  rw [mul_sub,abs_of_pos kp] at tail
  refine y.trans ((add_le_add f tail).trans ?_)
  exact le_of_eq (by ring)

#print axioms Bound.exact_row
#print axioms Bound.centering

end OrdinaryWildThreeHalves.Calibration
