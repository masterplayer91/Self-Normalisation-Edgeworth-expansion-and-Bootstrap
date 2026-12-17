import HD44.XRRoot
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


theorem coefficient_units {ι : Type} [Fintype ι] {a : ι → ℂ}
    (hn : 0 ≤ H) (h : (∑ i, ‖a i‖) ≤ H) :
    ∃ α : ι → ℂ, (∑ i, ‖α i‖) ≤ 1 ∧ ∀ i, a i = (H:ℂ)*α i := by
  rcases hn.eq_or_lt with eq|hp
  · subst H
    refine ⟨fun _ => 0,by simp,fun i => ?_⟩
    have hi := (single_le_sum (f:=fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans h
    simpa using norm_le_zero_iff.mp hi
  refine ⟨fun i => a i/(H:ℂ),?_,fun i => ?_⟩
  · simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,←sum_div]
    exact (div_le_one hp).mpr h
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem raw_scale {α : Fin p → ℂ} (eq : ∀ i, a i = (H:ℂ)*α i)
    (n : ℕ) (x : Vec p) : raw n a x = (H:ℂ)*raw n α x := by
  simp only [raw,eq,mul_assoc,mul_sum]

theorem num_scale {α : Fin p → ℂ} (eq : ∀ i, a i = (H:ℂ)*α i) (P : RowLaw p)
    (n : ℕ) (x : Vec p) : num P n a x = (H:ℂ)*num P n α x := by
  simp only [num,raw_scale eq,integral_const_mul,mul_sub]

theorem mark_scale {β : Slot p → ℂ} (eq : ∀ i, b i = (H:ℂ)*β i) (P : RowLaw p)
    (n d : ℕ) (x : Vec p) : mark P n b d x = (H:ℂ)*mark P n β d x := by
  simp only [mark,eq,mul_assoc,mul_sum,mul_ite,mul_zero]

theorem normalized_raw (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1) (x : Vec p) :
    ‖raw n a x‖ ≤ mu n p * rootBound M a b x ∧
    ‖num P n a x‖ ≤ mu n p * rootBound M a b x := by
  have z := scaled_control (n:=n) mn mom ha hb (d:=1) le_rfl (by decide)
    (f:=raw n a) (fun y _ h => by simpa using raw_scaled n ha b y h) x
  rw [pow_one] at z
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans z,(norm_sub_le _ _).trans z⟩

theorem normalized_mark (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1)
    (dl : 1 ≤ d) (du : d ≤ 6) (x : Vec p) :
    ‖mark P n b d x‖ ≤ (mu n p * rootBound M a b x)^d := by
  rw [mark_eq]
  exact (norm_sub_le _ _).trans (scaled_control mn mom ha hb dl du
    (f:=rawMark n b d) (fun y _ h => rawMark_scaled n hb a d y h) x)

theorem comp_norm (n : ℕ) [NeZero n] (ha : (∑ j, ‖a j‖) ≤ H) (x : Vec p) :
    ‖raw n a x‖ ≤ H * cap n p := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (cap_pos n p).le)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (comp_cap ..) (norm_nonneg _)

theorem centered_cap (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) :
    |centeredSlot P n s x| ≤ 2 * cap n p ^ degree s := by
  have z := (abs_integral_le_integral_abs (μ:=(P:Measure (Vec p))) (f:=rawSlot n s)).trans
    (integral_mono (rawSlot_int P n s).abs (integrable_const _) (rawSlot_cap n s))
  rw [integral_const,measureReal_univ_eq_one,one_smul] at z
  rw [two_mul,centeredSlot]
  exact (abs_sub _ _).trans (add_le_add (rawSlot_cap n s x) z)

theorem num_cap (P : RowLaw p) (n : ℕ) [NeZero n] (ha : (∑ j, ‖a j‖) ≤ H) (x : Vec p) :
    ‖num P n a x‖ ≤ 2 * H * cap n p := by
  have z := norm_integral_le_of_norm_le (μ:=(P:Measure (Vec p))) (f:=raw n a)
    (integrable_const _) (ae_of_all _ (comp_norm n ha))
  rw [integral_const,measureReal_univ_eq_one,one_smul] at z
  rw [num,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (comp_norm n ha x) z)

theorem mark_cap (P : RowLaw p) (n : ℕ) [NeZero n] (hb : (∑ s, ‖b s‖) ≤ H)
    (d : ℕ) (x : Vec p) : ‖mark P n b d x‖ ≤ 2 * H * cap n p := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm 2,mul_assoc]
  have cp := cap_pos n p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * cap n p))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  split_ifs
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((centered_cap P n i x).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one cp.le (cap_le n p)
        (show degree i ≠ 0 from by have := degree_lo i; omega)) (by norm_num))) (norm_nonneg _)
  · rw [norm_zero]
    positivity

end HD44.Six.Counts.SparseRank.Pop
