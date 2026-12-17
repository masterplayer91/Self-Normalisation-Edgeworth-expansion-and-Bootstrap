import HD44.XRAtom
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


def rowCost (M : ℝ) := (6+5*M)^2
def momentCost (M : ℝ) := 27 * rowCost M ^ 6
theorem rowCost_one (mn : 0 ≤ M) : 1 ≤ rowCost M := one_le_pow₀ (by linarith)
theorem momentCost_one (mn : 0 ≤ M) : 1 ≤ momentCost M :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (rowCost_one mn))

theorem comp_int (P : RowLaw p) (n : ℕ) [NeZero n] (j : Fin p) :
    Integrable (comp n j) (P : Measure (Vec p)) :=
  (integrable_const (cap n p)).mono' (comp_meas n j).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact comp_cap n j x)

theorem rawSlot_int (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) :
    Integrable (rawSlot n s) (P : Measure (Vec p)) :=
  (integrable_const (cap n p ^ degree s)).mono' (rawSlot_meas n s).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact rawSlot_cap n s x)

theorem raw_meas (n : ℕ) (a : Fin p → ℂ) : Measurable (raw n a) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (comp_meas n i).complex_ofReal)

theorem raw_int (P : RowLaw p) (n : ℕ) [NeZero n] (a : Fin p → ℂ) :
    Integrable (raw n a) (P : Measure (Vec p)) :=
  integrable_finset_sum _ fun i _ => (comp_int P n i).ofReal.const_mul _

theorem num_meas (P : RowLaw p) (n : ℕ) (a : Fin p → ℂ) : Measurable (num P n a) :=
  (raw_meas n a).sub measurable_const

theorem num_int (P : RowLaw p) (n : ℕ) [NeZero n] (a : Fin p → ℂ) :
    Integrable (num P n a) (P : Measure (Vec p)) :=
  (raw_int P n a).sub (integrable_const _)

theorem num_mean (P : RowLaw p) (n : ℕ) [NeZero n] (a : Fin p → ℂ) :
    (∫ x, num P n a x ∂(P : Measure (Vec p))) = 0 := by
  unfold num
  rw [integral_sub (raw_int P n a) (integrable_const _),integral_const,measureReal_univ_eq_one,
    one_smul,sub_self]

theorem centeredSlot_meas (P : RowLaw p) (n : ℕ) (s : Slot p) :
    Measurable (centeredSlot P n s) :=
  (rawSlot_meas n s).sub measurable_const

theorem centeredSlot_int (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) :
    Integrable (centeredSlot P n s) (P : Measure (Vec p)) :=
  (rawSlot_int P n s).sub (integrable_const _)

theorem mark_meas (P : RowLaw p) (n : ℕ) (b : Slot p → ℂ) (d : ℕ) :
    Measurable (mark P n b d) := by
  apply Finset.measurable_sum
  intro s _
  split_ifs
  · exact measurable_const.mul (centeredSlot_meas P n s).complex_ofReal
  · exact measurable_const

theorem mark_int (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) (d : ℕ) :
    Integrable (mark P n b d) (P : Measure (Vec p)) := by
  apply integrable_finset_sum
  intro s _
  split_ifs
  · exact (centeredSlot_int P n s).ofReal.const_mul _
  · exact integrable_const _

theorem rawMark_int (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) (d : ℕ) :
    Integrable (rawMark n b d) (P : Measure (Vec p)) := by
  apply integrable_finset_sum
  intro s _
  split_ifs
  · exact (rawSlot_int P n s).ofReal.const_mul _
  · exact integrable_const _

theorem mark_eq (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) (d : ℕ) (x : Vec p) :
    mark P n b d x = rawMark n b d x - ∫ y, rawMark n b d y ∂(P : Measure (Vec p)) := by
  unfold mark rawMark
  rw [integral_finset_sum,←sum_sub_distrib]
  · apply sum_congr rfl
    intro s _
    split_ifs
    · rw [centeredSlot,Complex.ofReal_sub,mul_sub,integral_const_mul,integral_complex_ofReal]
    · simp
  · intro s _
    split_ifs
    · exact (rawSlot_int P n s).ofReal.const_mul _
    · exact integrable_const _

theorem mark_mean (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) (d : ℕ) :
    (∫ x, mark P n b d x ∂(P : Measure (Vec p))) = 0 := by
  simp_rw [mark_eq]
  rw [integral_sub (rawMark_int P n b d) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,sub_self]

end HD44.Six.Counts.SparseRank.Pop
