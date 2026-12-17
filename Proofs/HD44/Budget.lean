import HD44.Mass6
import HD44.Experiment
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

/-- The column weights are deterministic. Their total, rather than their
number, enters the price under each product change of measure. -/
structure Weights (p : ℕ) (C : ℝ) where
  w : Fin p → ℝ
  nn : ∀ j, 0 ≤ w j
  mass : ∑ j,w j ≤ C

def budget (n : ℕ) (K : ℝ) (ω : Weights p C) (x : Rows m p) :=
  bill (goalRate n p) K (widthScale n p) ω.w x

def priceConst (C K A M : ℝ) := 1+C*colConst K A M

theorem budget_pos [NeZero n] [NeZero p] (kn : 0 ≤ K) (ω : Weights p C) (x : Rows m p) :
    0 < budget n K ω x :=
  add_pos_of_pos_of_nonneg goal_pos (sum_nonneg fun j _ =>
    mul_nonneg (ω.nn _) (col_nn kn (by unfold widthScale;positivity) _ _))

theorem budget_split {l : ℕ} [NeZero n] [NeZero p]
    (ω : Weights p C) (x : Rows k p) (y : Rows l p) (kn : 0 ≤ K) :
    budget n K ω (Fin.append x y) ≤ budget n (2*K) ω x + budget n (2*K) ω y :=
  split x y kn (by unfold widthScale;positivity) goal_pos.le ω.nn

theorem budget_tilt [NeZero n] [NeZero p] [NeZero m] {P : RowLaw p}
    (size : m ≤ n) (kn : 0 ≤ K) (mn : 0 ≤ M) (rs : goalRate n p ≤ 1)
    (mom : Sixth (P:Measure (Vec p)) M)
    {g : Vec p → ℝ} (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (ω : Weights p C) :
    let Q := rowTilt P g gm cap
    Integrable (budget (m:=m) n K ω) (sample Q m) ∧
    (∫ x,budget n K ω x ∂sample Q m) ≤ priceConst C K A M * goalRate n p := by
  have r : 0 ≤ widthScale n p := by unfold widthScale;positivity
  have s := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (m:ℝ) ≤ n) r).trans_eq (cost_id p)
  exact price kn r mn s rs mom gm cap ω.nn ω.mass

theorem budget_mean [NeZero n] [NeZero p] [NeZero m] {P : RowLaw p}
    (size : m ≤ n) (kn : 0 ≤ K) (mn : 0 ≤ M) (rs : goalRate n p ≤ 1)
    (mom : Sixth (P:Measure (Vec p)) M) (ω : Weights p C) :
    Integrable (budget (m:=m) n K ω) (sample P m) ∧
    (∫ x,budget n K ω x ∂sample P m) ≤ priceConst C K 0 M * goalRate n p := by
  have cap : ∀ x : Vec p, |(0:ℝ)| ≤ 0 := by simp
  have e : rowTilt P (fun _ => 0) measurable_const cap = P := by
    apply Subtype.ext
    change (P:Measure (Vec p)).tilted (fun _ => 0) = _
    exact tilted_const _ 0
  have b := budget_tilt size kn mn rs mom (g:=fun _ => 0) measurable_const cap ω
  simpa only [e] using b

theorem budget_exception [NeZero n] [NeZero p] {P : RowLaw p}
    (kn : 0 ≤ K) (mn : 0 ≤ M) (rs : goalRate n p ≤ 1)
    (mom : Sixth (P:Measure (Vec p)) M) (ω : Weights p C) (dp : 0 < δ) :
    (sample P n).real {x|δ ≤ budget n K ω x} ≤ priceConst C K 0 M / δ * goalRate n p := by
  have h := budget_mean (le_refl n) kn mn rs mom ω
  have t := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (budget_pos kn ω x).le) h.1 δ
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ dp).mpr (by rw [mul_comm];exact t.trans h.2)

theorem budget_meas (ω : Weights p C) :
    Measurable (budget (m:=m) n K ω) := by
  unfold budget bill column paid
  fun_prop

/- Large coordinates indexed by any data-dependent set are allowed.
The comparison weights, by contrast, are chosen before seeing the rows. -/
theorem omitted (ω : Weights p C) (x : Rows m p)
    (kn : 0 ≤ K) (I : Finset (Fin p))
    (large : ∀ j ∈ I, δ ≤ widthScale n p * ∑ i, x i j ^ 6) :
    δ * ∑ j ∈ I, ω.w j ≤ budget n K ω x := by
  have r : 0 ≤ widthScale n p := by unfold widthScale;positivity
  unfold budget bill
  rw [mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold goalRate;positivity))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun j _ _ => mul_nonneg (ω.nn j) (col_nn kn r _ _)))
  apply sum_le_sum
  intro j hj
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (ω.nn j)
  apply (large j hj).trans
  apply le_add_of_nonneg_right
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg kn
    (sum_nonneg fun _ _ => le_min zero_le_one (by positivity))))

end HD44
