import HD44.Marks
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable [NeZero n] [NeZero p]
def cutoff (n p : ℕ) := √(n:ℝ) / Dsize n p
theorem cut_pos : 0 < cutoff n p := by
  have d := lt_of_lt_of_le zero_lt_one (size_lb (n:=n) (p:=p))
  have z : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold cutoff;positivity

theorem cut_scale (n p : ℕ) [NeZero n] [NeZero p] :
    (cutoff n p ^ 6)⁻¹ = widthScale n p := by
  unfold cutoff widthScale
  rw [div_pow,inv_div,show (6:ℕ)=2*3 from rfl, pow_mul (√(n:ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
theorem cut_freq (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    n * (∫ y,marked (cutoff n p) j y ∂(P:Measure (Vec p))) ≤ M * goalRate n p := by
  refine (mul_le_mul_of_nonneg_left (rare mom cut_pos j) (Nat.cast_nonneg n)).trans_eq ?_
  rw [div_eq_mul_inv,cut_scale,mul_left_comm,cost_id]

def colAvg (f : Fin p → Rows n p → ℝ) (x : Rows n p) :=
  (∑ j,f j x)/(p:ℝ)
def removed (x : Rows n p) := colAvg (number (cutoff n p)) x
def charge (K : ℝ) (x : Rows n p) :=
  colAvg (fun j y => exp (K*number (cutoff n p) j y)-1) x
def coeff (K M : ℝ) := (exp K-1)^2 * exp (exp K-1) * M^2
theorem avg_mean {f : Fin p → Rows n p → ℝ}
    (fi : ∀ j, Integrable (f j) (sample P n))
    (fb : ∀ j, (∫ x,f j x ∂sample P n) ≤ a) :
    Integrable (colAvg f) (sample P n) ∧ (∫ x,colAvg f x ∂sample P n) ≤ a := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  constructor
  · exact (integrable_finset_sum _ (fun j _ => fi j)).div_const _
  unfold colAvg
  rw [integral_div,integral_finset_sum _ (fun j _ => fi j)]
  apply (div_le_iff₀ pp).mpr
  exact (sum_le_sum (fun j _ => fb j)).trans_eq (by simp [mul_comm])

theorem expected_removed (mom : Sixth (P:Measure (Vec p)) M) :
    Integrable removed (sample P n) ∧
    (∫ x,removed x ∂sample P n) ≤ M*goalRate n p := by
  apply avg_mean (num_int P)
  intro j;rw [num_exact];exact cut_freq mom j

theorem charge_id (K : ℝ) (x : Rows n p) :
    charge K x - (exp K-1)*removed x = colAvg (excess K (cutoff n p)) x := by
  unfold charge removed colAvg excess
  simp only [sum_sub_distrib,←mul_sum,sub_div,mul_div_assoc]

theorem charge_law (kn : 0 ≤ K) (mn : 0 ≤ M)
    (mom : Sixth (P:Measure (Vec p)) M) (small : M*goalRate n p ≤ 1) :
    Integrable (fun x => charge K x - (exp K-1)*removed x) (sample P n) ∧
    (∫ x, charge K x - (exp K-1)*removed x ∂sample P n) ≤ coeff K M * goalRate n p^2 := by
  simp_rw [charge_id]
  apply avg_mean (extra_int kn P)
  intro j
  refine (higher_marks P (mark_meas j) K kn (mark_bit j) (cut_freq mom j)
    (mul_nonneg mn goal_pos.le) small).trans_eq ?_
  unfold coeff;ring

theorem charge_exception (kn : 0 ≤ K) (mn : 0 ≤ M)
    (mom : Sixth (P:Measure (Vec p)) M) (small : M*goalRate n p ≤ 1) :
    (sample P n).real {x | goalRate n p + (exp K-1)*removed x ≤ charge K x} ≤
      coeff K M * goalRate n p := by
  have nn (x : Rows n p) : 0 ≤ charge K x - (exp K-1)*removed x := by
    rw [charge_id];exact div_nonneg (sum_nonneg (fun _ _ => extra_nn _ _)) (Nat.cast_nonneg _)
  have h := charge_law kn mn mom small
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) h.1 (goalRate n p)
  have z := m.trans h.2
  simp_rw [le_sub_iff_add_le] at z
  exact le_of_mul_le_mul_left (z.trans_eq (by ring)) goal_pos

theorem mark_row (j : Fin p) (y : Vec p) :
    marked (cutoff n p) j y ≤ widthScale n p * y j ^6 := by
  rw [←cut_scale]
  unfold marked;split_ifs with h
  · rw [le_inv_mul_iff₀ (pow_pos (cut_pos (n:=n) (p:=p)) 6),mul_one,
       ←Even.pow_abs (by decide : Even 6) (y j)]
    exact pow_le_pow_left₀ cut_pos.le h.le _
  · positivity


def uniformWeights (p : ℕ) [NeZero p] : Weights p 1 where
  w _ := (p:ℝ)⁻¹
  nn _ := by positivity
  mass := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
    simp [mul_inv_cancel₀ pp.ne']

theorem count_pay (x : Rows n p) :
    removed x ≤ budget n 0 (uniformWeights p) x - goalRate n p := by
  unfold removed colAvg budget bill column paid uniformWeights
  simp only [zero_mul,exp_zero,sub_self,add_zero,add_sub_cancel_left]
  rw [div_eq_inv_mul,mul_sum]
  refine sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun i _ => mark_row j (x i)

theorem deleted_control (kn : 0 ≤ K) (mn : 0 ≤ M)
    (mom : Sixth (P:Measure (Vec p)) M) (small : M*goalRate n p ≤ 1) :
    (sample P n).real {x | exp K * budget n 0 (uniformWeights p) x < charge K x} ≤
      coeff K M * goalRate n p := by
  refine (measureReal_mono ?_).trans (charge_exception kn mn mom small)
  intro x hx
  have r := mul_le_mul_of_nonneg_left (count_pay x) (sub_nonneg.mpr (one_le_exp kn))
  change exp K * budget n 0 (uniformWeights p) x < charge K x at hx
  have h : 0 ≤ removed x := div_nonneg (sum_nonneg (fun _ _ => num_nn _ _)) (Nat.cast_nonneg _)
  change goalRate n p + (exp K - 1)*removed x ≤ charge K x
  nlinarith only [hx,r,h,count_pay x,mul_nonneg (sub_nonneg.mpr (one_le_exp kn))
    (goal_pos (n:=n) (p:=p)).le]
end HD44.Six
