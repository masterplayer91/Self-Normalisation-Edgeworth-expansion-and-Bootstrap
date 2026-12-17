import HD44.XRDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


def cap (n p : ℕ) := mu n p * cutoff n p

theorem cap_pos (n p : ℕ) [NeZero n] [NeZero p] : 0 < cap n p := mul_pos mu_pos cut_pos

theorem cap_le (n p : ℕ) [NeZero n] [NeZero p] : cap n p ≤ 1 := by
  have h : cap n p ^ 2 ≤ 1 := (le_mul_of_one_le_right (sq_nonneg _) size_lb).trans_eq
    (Osc.Cubic.mu_cut n p)
  nlinarith [sq_nonneg (cap n p - 1)]

theorem comp_meas (n : ℕ) (j : Fin p) : Measurable (comp n j) :=
  measurable_const.mul ((core_meas _).comp (measurable_pi_apply _))

theorem comp_cap (n : ℕ) [NeZero n] (j : Fin p) (x : Vec p) : |comp n j x| ≤ cap n p := by
  rw [comp,abs_mul,abs_of_pos mu_pos]
  exact mul_le_mul_of_nonneg_left (cap_core cut_pos.le _) mu_pos.le

theorem comp_le (n : ℕ) [NeZero n] (j : Fin p) (x : Vec p) :
    |comp n j x| ≤ mu n p * |x j| := by
  rw [comp,abs_mul,abs_of_pos mu_pos]
  apply mul_le_mul_of_nonneg_left _ mu_pos.le
  unfold core
  split <;> simp

theorem degree_lo (s : Slot p) : 2 ≤ degree s := by cases s <;> simp [degree]
theorem degree_hi (s : Slot p) : degree s ≤ 4 := by cases s <;> simp [degree]

theorem rawSlot_meas (n : ℕ) (s : Slot p) : Measurable (rawSlot n s) := by
  have f := comp_meas (p:=p) n
  cases s <;> unfold rawSlot <;> simp only <;> repeat first | exact f _ | apply Measurable.mul

theorem rawSlot_le (n : ℕ) (s : Slot p) (x : Vec p)
    (bound : ∀ i, |comp n (s.lab i) x| ≤ B) :
    |rawSlot n s x| ≤ B ^ degree s := by
  have bn := (abs_nonneg _).trans (bound 0)
  have h₂ := mul_le_mul (bound 1) (bound 2) (abs_nonneg _) bn
  have h₃ := mul_le_mul h₂ (bound 3) (abs_nonneg _) (mul_nonneg bn bn)
  have a := mul_le_mul (bound 0) (bound 1) (abs_nonneg _) bn
  have b := mul_le_mul (bound 0) h₂ (by positivity) bn
  have c := mul_le_mul (bound 0) h₃ (by positivity) bn
  cases s with
  | cov j k => simpa [Slot.lab,rawSlot,degree,abs_mul,pow_two] using a
  | third j k l =>
    simp only [rawSlot,degree,abs_mul]
    exact b.trans_eq (by ring)
  | fourth j k l m =>
    simp only [rawSlot,degree,abs_mul]
    exact c.trans_eq (by ring)

theorem rawSlot_cap (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) :
    |rawSlot n s x| ≤ cap n p ^ degree s :=
  rawSlot_le n s x fun _ => comp_cap ..

theorem atom_scale {u R : ℝ} (hn : 0 ≤ R) (hd : d ≤ 6) :
    |u|^d * R^(6-d) ≤ R^6 + u^6 := by
  rcases le_total |u| R with a|a
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a d)
      (pow_nonneg hn _)).trans ?_
    rw [←pow_add,Nat.add_sub_of_le hd]
    exact le_add_of_nonneg_right (by positivity)
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn a (6-d)) (by positivity)).trans ?_
    rw [←pow_add,Nat.add_sub_of_le hd,Even.pow_abs (by decide : Even 6)]
    exact le_add_of_nonneg_left (by positivity)

def slotCost (s : Slot p) (x : Vec p) := ∑ j, (x (s.lab j))^6

theorem rawSlot_scaled (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) (hn : 0 ≤ B) :
    |rawSlot n s x| * B^(6-degree s) ≤ mu n p ^ degree s * (B^6 + slotCost s x) := by
  obtain ⟨k,km,hk⟩ := exists_max_image univ (fun i => |x (s.lab i)|) univ_nonempty
  have h (i) := (comp_le n (s.lab i) x).trans (mul_le_mul_of_nonneg_left (hk i (mem_univ _))
    mu_pos.le)
  refine (mul_le_mul_of_nonneg_right (rawSlot_le n s x h) (pow_nonneg hn _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((atom_scale hn ((degree_hi s).trans (by decide))).trans
    (add_le_add le_rfl (single_le_sum (f:=fun i => x (s.lab i)^6) (fun _ _ => by positivity) km)))
    (pow_nonneg mu_pos.le _)

end HD44.Six.Counts.SparseRank.Pop
