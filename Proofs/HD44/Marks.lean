import HD44.Six
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

def marked (B : ℝ) (j : Fin p) (y : Vec p) : ℝ := if B < |y j| then 1 else 0
def number (B : ℝ) (j : Fin p) (x : Rows n p) := ∑ i,marked B j (x i)
def excess (K B : ℝ) (j : Fin p) (x : Rows n p) :=
  exp (K*number B j x)-1-(exp K-1)*number B j x

theorem mark_meas (j : Fin p) : Measurable (marked b j) := by
  unfold marked
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j).abs)
    measurable_const measurable_const
theorem mark_bit (j : Fin p) (y : Vec p) :
    marked b j y = 0 ∨ marked b j y = 1 := by unfold marked;split <;> simp
theorem mark_nn (j : Fin p) (y : Vec p) : 0 ≤ marked b j y := by
  rcases mark_bit (b:=b) j y with e|e <;> simp [e]
theorem mark_le (j : Fin p) (y : Vec p) : marked b j y ≤ 1 := by
  rcases mark_bit (b:=b) j y with e|e <;> simp [e]
theorem mark_int (P : RowLaw p) (j : Fin p) : Integrable (marked b j) (P:Measure (Vec p)) :=
  int_bdd _ (mark_meas j) (V:=1) (fun y => by rw [abs_of_nonneg (mark_nn _ _)]; exact mark_le j y)

theorem rare (mom : Sixth (P:Measure (Vec p)) M) (bp : 0 < b) (j : Fin p) :
    (∫ y,marked b j y ∂(P:Measure (Vec p))) ≤ M/b^6 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←integral_mul_const]
  refine (integral_mono ((mark_int P j).mul_const _) (mom.int6 j) ?_).trans (mom.mom6 j)
  intro y
  change marked b j y * b^6 ≤ y j^6
  unfold marked;split_ifs with h
  · rw [one_mul,←Even.pow_abs (by decide : Even 6) (y j)]
    exact pow_le_pow_left₀ bp.le h.le _
  rw [zero_mul]; positivity

theorem num_meas (j : Fin p) : Measurable (number (n:=n) b j) :=
  Finset.measurable_sum _ (fun i _ => (mark_meas j).comp (measurable_pi_apply i))
theorem num_nn (j : Fin p) (x : Rows n p) : 0 ≤ number b j x :=
  sum_nonneg fun _ _ => mark_nn _ _
theorem num_le (j : Fin p) (x : Rows n p) : number b j x ≤ n :=
  (sum_le_sum fun i _ => mark_le (b:=b) j (x i)).trans_eq (by simp)
theorem num_int (P : RowLaw p) (j : Fin p) :
    Integrable (number (n:=n) b j) (sample P n) :=
  int_bdd _ (num_meas _) (V:=n) (fun x => by rw [abs_of_nonneg (num_nn _ _)];exact num_le j x)
theorem num_exact (P : RowLaw p) (j : Fin p) :
    (∫ x, number b j x ∂sample P n) = n*(∫ y, marked b j y ∂(P:Measure (Vec p))) := by
  have pr := fun i : Fin n => sample_row_preserving P i
  have eq (i : Fin n) : (∫ x, marked b j (x i) ∂sample P n) =
      ∫ y,marked b j y ∂(P:Measure (Vec p)) := by
    have t := integral_map (μ:=sample P n) (f:=marked b j) (pr i).measurable.aemeasurable
      (mark_meas j).aestronglyMeasurable
    rw [(pr i).map_eq] at t
    exact t.symm
  unfold number
  have z (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => marked b j (x i)) (sample P n) :=
    ((pr i).integrable_comp (mark_meas (b:=b) j).aestronglyMeasurable).mpr (mark_int P j)
  rw [integral_finset_sum _ z]
  simp_rw [eq]; simp

theorem extra_nn (j : Fin p) (x : Rows n p) : 0 ≤ excess K b j x := by
  suffices aux : ∀ S : Finset (Fin n), 1+(exp K-1)*(∑ i ∈ S,marked b j (x i)) ≤
      exp (K*∑ i ∈ S,marked b j (x i)) by
    unfold excess number;linarith [aux univ]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    rcases mark_bit (b:=b) j (x i) with e|e
    · simpa [e] using ih
    rw [e,mul_add K 1,mul_one,exp_add]
    have h := mul_le_mul_of_nonneg_left ih (exp_nonneg K)
    have u := sum_nonneg (s:=S) (fun i _ => mark_nn (b:=b) j (x i))
    nlinarith only [h,mul_nonneg (sq_nonneg (exp K-1)) u]

theorem exp_num_int (kn : 0 ≤ K) (P : RowLaw p) (j : Fin p) :
    Integrable (fun x => exp (K*number b j x)) (sample P n) := by
  apply int_bdd _ (measurable_const.mul (num_meas _)).exp (V:=exp (K*n))
  intro x
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (num_le _ _) kn)

theorem extra_int (kn : 0 ≤ K) (P : RowLaw p) (j : Fin p) :
    Integrable (excess K b j) (sample P n) :=
  ((exp_num_int kn P j).sub (integrable_const (1:ℝ))).sub ((num_int P j).const_mul _)

end HD44.Six
