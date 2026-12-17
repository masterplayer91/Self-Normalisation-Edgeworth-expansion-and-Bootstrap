import HD44.XRNormalize
import HD44.XRSum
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


def rawAll (n : ℕ) (b : Slot p → ℂ) (x : Vec p) :=
  ∑ s, b s * (rawSlot n s x:ℂ)

def allMark (P : RowLaw p) (n : ℕ) (b : Slot p → ℂ) (x : Vec p) :=
  ∑ s, b s * (centeredSlot P n s x:ℂ)

theorem allMark_eq (P : RowLaw p) (n : ℕ) [NeZero n] (b : Slot p → ℂ) (x : Vec p) :
    allMark P n b x = rawAll n b x - ∫ y, rawAll n b y ∂(P : Measure (Vec p)) := by
  unfold allMark rawAll
  rw [integral_finset_sum,←sum_sub_distrib]
  · apply sum_congr rfl
    intro s _
    rw [centeredSlot,Complex.ofReal_sub,mul_sub,integral_const_mul,integral_complex_ofReal]
  · exact fun s _ => (rawSlot_int P n s).ofReal.const_mul _

theorem allMark_cap (P : RowLaw p) (n : ℕ) [NeZero n] (hb : ∑ s, ‖b s‖ ≤ B)
    (x : Vec p) : ‖allMark P n b x‖ ≤ 2 * B / Dsize n p := by
  refine (norm_sum_le _ _).trans ?_
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have eq : 2 * B / Dsize n p = B * (2 * cap n p ^ 2) := by
    rw [div_eq_iff dp.ne']
    have u : cap n p ^ 2 * Dsize n p = 1 := Osc.Cubic.mu_cut n p
    rw [mul_assoc,mul_assoc,u,mul_one,mul_comm]
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2 * cap n p ^ 2))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((centered_cap P n i x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (cap_pos n p).le
      (cap_le n p) (degree_lo i)) (by norm_num))) (norm_nonneg _)

theorem rawSlot_second (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) (hn : 0 ≤ B) :
    |rawSlot n s x| * B^4 ≤ mu n p^2 * (B^6 + slotCost s x) := by
  obtain ⟨k,km,hk⟩ := exists_max_image univ (fun i => |comp n (s.lab i) x|) univ_nonempty
  have h := (rawSlot_le n s x (fun i => hk i (mem_univ _))).trans
    ((pow_le_pow_of_le_one (abs_nonneg _) ((comp_cap n (s.lab k) x).trans (cap_le n p))
      (degree_lo s)).trans (pow_le_pow_left₀ (abs_nonneg _) (comp_le n (s.lab k) x) _))
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hn _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((atom_scale (d:=2) hn (by decide)).trans
    (add_le_add le_rfl (single_le_sum (f:=fun i => x (s.lab i)^6) (fun _ _ => by positivity) km)))
    (sq_nonneg _)

theorem rawAll_scaled (n : ℕ) [NeZero n] (hb : (∑ s, ‖b s‖) ≤ 1)
    (a : Fin p → ℂ) (x : Vec p) (hn : 0 ≤ B) :
    ‖rawAll n b x‖ * B^4 ≤ mu n p^2 * (B^6 + credit a b x) := by
  have z (s : Slot p) : ‖b s * (rawSlot n s x:ℂ)‖ * B^4 ≤
      mu n p ^2 * (‖b s‖ * B^6 + ‖b s‖ * slotCost s x) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,←mul_add,mul_left_comm (mu n p^2)]
    exact mul_le_mul_of_nonneg_left (rawSlot_second n s x hn) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hn 4)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => z i)).trans ?_
  rw [←mul_sum,sum_add_distrib,←sum_mul,credit]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_add_of_nonneg_left ?_)) (by positivity)
  · exact mul_le_of_le_one_left (by positivity) hb
  · positivity

theorem normalized_all (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1) (x : Vec p) :
    ‖allMark P n b x‖ ≤ (mu n p * rootBound M a b x)^2 := by
  rw [allMark_eq]
  exact (norm_sub_le _ _).trans (scaled_control mn mom ha hb (d:=2) (by decide) (by decide)
    (f:=rawAll n b) (fun y _ h => rawAll_scaled n hb a y h) x)

theorem allMark_scale {β : Slot p → ℂ} (eq : ∀ i, b i = (H:ℂ)*β i) (P : RowLaw p)
    (n : ℕ) (x : Vec p) : allMark P n b x = (H:ℂ)*allMark P n β x := by
  simp only [allMark,eq,mul_assoc,mul_sum]

end HD44.Six.Counts.SparseRank.Pop
