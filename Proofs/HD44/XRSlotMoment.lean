import HD44.XRScaled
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


theorem rawSlot_cube (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) :
    |rawSlot n s x| ^ 3 ≤ mu n p ^ 6 * slotCost s x := by
  obtain ⟨k,km,hk⟩ := exists_max_image univ (fun i => |comp n (s.lab i) x|) univ_nonempty
  have h := (rawSlot_le n s x (fun i => hk i (mem_univ _))).trans
    ((pow_le_pow_of_le_one (abs_nonneg _) ((comp_cap n (s.lab k) x).trans (cap_le n p))
      (degree_lo s)).trans (pow_le_pow_left₀ (abs_nonneg _) (comp_le n (s.lab k) x) _))
  refine (pow_le_pow_left₀ (abs_nonneg _) h 3).trans ?_
  rw [←pow_mul,show 2*3 = (6:ℕ) by decide,mul_pow,Even.pow_abs (by decide : Even 6)]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i => x (s.lab i)^6)
    (fun _ _ => by positivity) km) (by positivity)

theorem rawSlot_square_le (n : ℕ) [NeZero n] (s : Slot p) (x : Vec p) :
    (rawSlot n s x)^2 ≤ (1+slotCost s x)*(mu n p^2)^2 := by
  have mp := mu_pos (n:=n) (p:=p)
  have un : 0 ≤ slotCost s x := by unfold slotCost; positivity
  rw [←sq_abs,add_mul,one_mul]
  rcases le_total |rawSlot n s x| (mu n p^2) with a|a
  · exact (pow_le_pow_left₀ (abs_nonneg _) a _).trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply le_of_mul_le_mul_right _ (pow_pos mp 2)
    refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans ?_
    rw [←pow_succ]
    exact (rawSlot_cube n s x).trans_eq (by ring)

theorem rawSlot_square (n : ℕ) [NeZero n] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (j : Slot p) :
    (∫ x, (rawSlot n j x)^2 ∂(P:Measure (Vec p))) ≤ (1+4*M)*(mu n p^2)^2 := by
  have fi : Integrable (slotCost j) (P:Measure (Vec p)) :=
    integrable_finset_sum _ fun i _ => mom.int6 (j.lab i)
  have vi : (∫ x, slotCost j x ∂(P:Measure (Vec p))) ≤ 4*M := by
    rw [show slotCost j = fun x => ∑ i, x (j.lab i)^6 by rfl,
      integral_finset_sum _ (fun i _ => mom.int6 (j.lab i))]
    simpa using sum_le_sum (s:=univ) (fun i _ => mom.mom6 (j.lab i))
  have un : 0 ≤ (1+4*M)*(mu n p^2)^2 := by positivity
  by_cases h : Integrable (fun x => rawSlot n j x^2) (P:Measure (Vec p))
  · refine (integral_mono h (((integrable_const (1:ℝ)).add fi).mul_const _) (rawSlot_square_le n j)).trans ?_
    rw [integral_mul_const,integral_add' (integrable_const _) fi,integral_const,
      measureReal_univ_eq_one,one_smul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl vi) (sq_nonneg _)
  · rw [integral_undef h]
    exact un

end HD44.Six.Counts.SparseRank.Pop
