import HD44.Capped6
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 1800000

/- Sixth-order adaptation of Section834Tilt. -/
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable {P : ProbabilityMeasure α} {Y g : α → ℝ} {r R : ℝ}

def tiltConst (K A M : ℝ) := K*exp K*(exp (2*A)*M)
def capConst (K A M : ℝ) := tiltConst K A M * exp (tiltConst K A M)

theorem cap_tilt (m : ℕ) (kn : 0 ≤ K) (rn : 0 ≤ r) (mn : 0 ≤ M)
    (bs : m*r ≤ R) (rs : R ≤ 1)
    (ym : Measurable Y) (yi : Integrable (fun x => Y x^6) (P:Measure α))
    (yb : (∫ x, Y x^6 ∂(P:Measure α)) ≤ M)
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ A) :
    let Q := rowTilt P g gm cap
    Integrable (paid (m:=m) K r Y) (sample Q m) ∧
    (∫ x, paid K r Y x ∂sample Q m) ≤ capConst K A M * R := by
  intro Q
  have i : Integrable (fun x => Y x^6) (Q:Measure α) := integrable_row_tilt P gm cap yi
  have b : (∫x, Y x^6 ∂(Q:Measure α)) ≤ exp (2*A)*M :=
    (tilted_expectation_bound P gm cap yi (fun x => by positivity)).trans
       (mul_le_mul_of_nonneg_left yb (exp_nonneg _))
  obtain ⟨ix,ex⟩ := paid_bound (m:=m) kn rn (by positivity) ym i b
  refine ⟨ix,ex.trans ?_⟩
  let C := tiltConst K A M
  have cn : 0 ≤ C := by unfold C tiltConst; positivity
  have nr := (show 0 ≤ (m:ℝ)*r by positivity).trans bs
  have z : (m:ℝ)*(K*exp K*r*(exp (2*A)*M)) ≤ C*R := by
    convert mul_le_mul_of_nonneg_left bs cn using 1
    unfold C tiltConst;ring
  refine (sub_le_sub (exp_le_exp.mpr z) le_rfl).trans (exp_surplus.trans ?_)
  exact (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right cn rs)) (mul_nonneg cn nr)).trans_eq
       (by unfold capConst C; ring)

omit [MeasurableSpace α] in
theorem cap_split {k l : ℕ} (x : Fin k → α) (y : Fin l → α) (kn : 0 ≤ K) (rn : 0 ≤ r) (Y : α → ℝ) :
    paid K r Y (Fin.append x y) ≤ paid (2*K) r Y x + paid (2*K) r Y y := by
  let u := K*∑ i, min 1 (r*(Y (x i))^6)
  let v := K*∑ i, min 1 (r*(Y (y i))^6)
  unfold paid
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, mul_assoc (2:ℝ) K]
  change exp (u+v)-1 ≤ exp (2*u)-1+(exp (2*v)-1)
  rw [exp_add, two_mul u, two_mul v,exp_add,exp_add]
  have un : 0 ≤ u := by unfold u; exact mul_nonneg kn (sum_nonneg fun i _ => le_min zero_le_one (by positivity))
  have vn : 0 ≤ v := by unfold v; exact mul_nonneg kn (sum_nonneg fun i _ => le_min zero_le_one (by positivity))
  nlinarith [sq_nonneg (exp u-exp v),one_le_exp_iff.mpr un,one_le_exp_iff.mpr vn]


end HD44
