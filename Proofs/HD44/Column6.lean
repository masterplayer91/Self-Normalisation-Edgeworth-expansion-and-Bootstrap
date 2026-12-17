import HD44.Tilt6
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 1800000

/- Sixth-order adaptation of Section834Column. -/
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable {P : ProbabilityMeasure α} {Y g : α → ℝ} {r R : ℝ}

/-- Full sixth power alongside the exponential charge of the capped sum. -/
def column (K r : ℝ) (Y : α → ℝ) (x : Fin m → α) :=
  r*(∑ i,Y (x i)^6) + paid K r Y x

def colConst (K A M : ℝ) := exp (2*A)*M+capConst K A M

theorem col_tilt [NeZero m] (kn : 0 ≤ K) (rn : 0 ≤ r) (mn : 0 ≤ M)
    (bs : m*r ≤ R) (rs : R ≤ 1)
    (ym : Measurable Y) (yi : Integrable (fun x => Y x^6) (P:Measure α))
    (yb : (∫ x, Y x^6 ∂(P:Measure α)) ≤ M)
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ A) :
    let Q := rowTilt P g gm cap
    Integrable (column (m:=m) K r Y) (sample Q m) ∧
    (∫ x, column K r Y x ∂sample Q m) ≤ colConst K A M * R := by
  intro Q
  have y : Measurable (fun x => Y x^6) := ym.pow_const _
  obtain ⟨i,b⟩ := tilted_average (n:=m) gm cap y yi (fun x => by positivity) yb
  obtain ⟨j,k⟩ := cap_tilt m kn rn mn bs rs ym yi yb gm cap
  let a := empirical (n:=m) (fun x => Y x^6)
  have eq : column (m:=m) K r Y = fun x => (m*r)*a x + paid K r Y x := by
    funext x
    unfold column a empirical
    rw [mul_comm (m:ℝ) r,mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  rw [eq]
  refine ⟨(i.const_mul _).add j,?_⟩
  rw [integral_add (i.const_mul _) j,integral_const_mul,colConst,add_mul]
  apply add_le_add _ k
  rw [mul_comm (exp (2*A)*M)]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans
    (mul_le_mul_of_nonneg_right bs (by positivity))

omit [MeasurableSpace α] in
theorem col_nn (kn : 0 ≤ K) (rn : 0 ≤ r) (Y : α → ℝ) (x : Fin m → α) :
    0 ≤ column K r Y x := by
  refine add_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp_iff.mpr ?_))
  exact mul_nonneg kn (sum_nonneg fun i _ => le_min zero_le_one (by positivity))

omit [MeasurableSpace α] in
theorem col_split {k l : ℕ} (x : Fin k → α) (y : Fin l → α)
    (kn : 0 ≤ K) (rn : 0 ≤ r) (Y : α → ℝ) :
    column K r Y (Fin.append x y) ≤ column (2*K) r Y x + column (2*K) r Y y := by
  unfold column
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add]
  linarith only [cap_split x y kn rn Y]


end HD44
