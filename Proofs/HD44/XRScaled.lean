import HD44.XRMeasure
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


def credit (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) :=
  (∑ j, ‖a j‖ * x j^6) + ∑ s, ‖b s‖ * slotCost s x

theorem credit_nonneg (a : Fin p → ℂ) (b : Slot p → ℂ) (x : Vec p) : 0 ≤ credit a b x := by
  unfold credit slotCost
  positivity

theorem credit_moment (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (ha : (∑ j, ‖a j‖) ≤ 1) (hb : (∑ s, ‖b s‖) ≤ 1) :
    Integrable (credit a b) (P:Measure (Vec p)) ∧
    (∫ x, credit a b x ∂(P:Measure (Vec p))) ≤ 5*M := by
  have u (j : Fin p) (_ : j ∈ univ) := (mom.int6 j).const_mul ‖a j‖
  have v (s : Slot p) (_ : s ∈ univ) : Integrable (slotCost s) (P:Measure (Vec p)) :=
    integrable_finset_sum _ fun i _ => mom.int6 (s.lab i)
  have w (s : Slot p) (hs : s ∈ univ) := (v s hs).const_mul ‖b s‖
  have vi (s : Slot p) : (∫ x, slotCost s x ∂(P:Measure (Vec p))) ≤ 4*M := by
    rw [show slotCost s = fun x => ∑ j, x (s.lab j)^6 by rfl,
      integral_finset_sum _ (fun i _ => mom.int6 (s.lab i))]
    simpa using sum_le_sum (s:=univ) (fun i _ => mom.mom6 (s.lab i))
  refine ⟨(integrable_finset_sum _ u).add (integrable_finset_sum _ w),?_⟩
  unfold credit
  rw [integral_add (integrable_finset_sum _ u) (integrable_finset_sum _ w),
    integral_finset_sum _ u,integral_finset_sum _ w]
  simp_rw [integral_const_mul]
  refine le_trans (add_le_add
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mom.mom6 i) (norm_nonneg (a i)))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vi i) (norm_nonneg (b i)))) ?_
  rw [←sum_mul,←sum_mul]
  linarith only [mul_le_mul_of_nonneg_right ha mn,mul_le_mul_of_nonneg_right hb mn]

theorem raw_scaled (n : ℕ) [NeZero n] (ha : (∑ j, ‖a j‖) ≤ 1)
    (b : Slot p → ℂ) (x : Vec p) (hn : 0 ≤ B) :
    ‖raw n a x‖ * B^5 ≤ mu n p * (B^6 + credit a b x) := by
  have mp := mu_pos (n:=n) (p:=p)
  have z (j : Fin p) : ‖a j * (comp n j x:ℂ)‖ * B^5 ≤
      mu n p * (‖a j‖ * B^6 + ‖a j‖ * x j^6) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have v : |x j| * B^5 ≤ B^6 + x j^6 := by simpa using atom_scale (u:=x j) (d:=1) hn (by decide)
    have u := mul_le_mul_of_nonneg_right (comp_le n j x) (pow_nonneg hn 5)
    rw [mul_assoc (mu n p)] at u
    have u := u.trans (mul_le_mul_of_nonneg_left v mp.le)
    rw [mul_assoc,←mul_add,mul_left_comm (mu n p)]
    exact mul_le_mul_of_nonneg_left u (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hn 5)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => z i)).trans ?_
  rw [←mul_sum,sum_add_distrib,←sum_mul,credit]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_add_of_nonneg_right ?_)) mp.le
  · exact mul_le_of_le_one_left (by positivity) ha
  · unfold slotCost
    positivity

theorem rawMark_scaled (n : ℕ) [NeZero n] (hb : (∑ s, ‖b s‖) ≤ 1)
    (a : Fin p → ℂ) (d : ℕ) (x : Vec p) (hn : 0 ≤ B) :
    ‖rawMark n b d x‖ * B^(6-d) ≤ mu n p^d * (B^6 + credit a b x) := by
  have mp := mu_pos (n:=n) (p:=p)
  have z (s : Slot p) : ‖if degree s = d then b s * (rawSlot n s x:ℂ) else 0‖ * B^(6-d) ≤
      mu n p ^d * (‖b s‖ * B^6 + ‖b s‖ * slotCost s x) := by
    split_ifs with h
    · subst d
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,←mul_add,mul_left_comm (mu n p^degree s)]
      exact mul_le_mul_of_nonneg_left (rawSlot_scaled n s x hn) (norm_nonneg _)
    · rw [norm_zero,zero_mul]
      unfold slotCost
      positivity
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hn (6-d))).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => z i)).trans ?_
  rw [←mul_sum,sum_add_distrib,←sum_mul,credit]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_add_of_nonneg_left ?_)) (by positivity)
  · exact mul_le_of_le_one_left (by positivity) hb
  · positivity

end HD44.Six.Counts.SparseRank.Pop
