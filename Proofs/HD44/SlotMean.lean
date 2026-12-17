import HD44.SlotInput
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

theorem monomial_six (x : Vec p) (n : ℕ) (de : 2 ≤ deg e) (u : deg e ≤ 4) :
    |mono e (clip n x)| ≤ 1 + ∑ j ∈ supp e, x j ^6 := by
  have ne : (supp e).Nonempty := by
    by_contra a
    have c (j : Fin p) : (e j:ℕ) = 0 := Nat.eq_zero_of_not_pos
      (fun h => a ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp [deg,c] at de
  obtain ⟨k,hk,hm⟩ := exists_max_image (supp e) (fun l => |x l|) ne
  have v : |mono e (clip n x)| ≤ |x k| ^ deg e := by
    rw [mono,Finset.abs_prod,deg,←Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    by_cases h : 0 < (e i:ℕ)
    · have b : |clip n x i| ≤ |x i| := by
        unfold clip core;split
        · rw [abs_zero];exact abs_nonneg _
        exact le_rfl
      exact pow_le_pow_left₀ (abs_nonneg _) (b.trans (hm i (mem_filter.mpr ⟨mem_univ i,h⟩))) _
    simp [Nat.eq_zero_of_not_pos h]
  apply v.trans
  rcases le_total |x k| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => by positivity))
  have g := pow_le_pow_right₀ h (show deg e ≤ 6 by omega)
  rw [Even.pow_abs (by decide : Even 6)] at g
  exact g.trans ((single_le_sum (f:=fun j => x j^6) (by intros;positivity) hk).trans
    (le_add_of_nonneg_left zero_le_one))

theorem atom_int (P : RowLaw p) (n : ℕ) [NeZero n] (l : 2 ≤ deg e) (u : deg e ≤ 4) :
    Integrable (atom n e) (P:Measure (Vec p)) := by
  obtain ⟨ax⟩ := picked_axis (n:=n) l u (le_refl 1) 0
  have h := Input.int_axis ax P
  simp_rw [picked_row l u] at h
  exact h

include mn mom
theorem high_center (rs : goalRate n p ≤ 1) (l : 3 ≤ deg e) (u : deg e ≤ 4) :
    (picked n e 0).Centered P n (1+4*M) := by
  have h : 2 ≤ deg e := by omega
  refine ⟨picked_axis h u (by linarith) _,?_⟩
  simp only [picked_row h u,show (picked n e 0).shift = 0 from rfl,zero_add,abs_mul,
    abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
  have mp := mu_pos (n:=n) (p:=p)
  have ep : n*mu n p ^3 ≤ 1 := by
    change eps n p ≤ 1
    by_contra! a
    rw [←rate_eq] at rs
    exact (not_lt.mpr rs) (one_lt_pow₀ a (by decide : (4:ℕ) ≠ 0))
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have mu' : mu n p ≤ 1 := by
    by_contra! hw
    have hm := one_lt_pow₀ hw (by decide : (3:ℕ) ≠ 0)
    linarith only [ep,hm,one_lt_pow₀ hw (by decide : (3:ℕ) ≠ 0),
      le_mul_of_one_le_left (pow_nonneg mp.le 3) np]
  have v (x : Vec p) : |atom n e x| ≤ mu n p^3*(1+∑ j ∈ supp e,x j^6) := by
    rw [atom,abs_mul,abs_of_nonneg (pow_nonneg mp.le _)]
    exact mul_le_mul (pow_le_pow_of_le_one mp.le mu' l) (monomial_six x n h u)
      (abs_nonneg _) (by positivity)
  have g := integral_mono (atom_int P n h u).abs
    (((integrable_const (1:ℝ)).add (integrable_finset_sum (supp e) (fun j _ =>
      mom.int6 j))).const_mul (mu n p^3)) v
  rw [integral_const_mul,integral_add' (integrable_const _) (integrable_finset_sum _ (fun j _ =>
    mom.int6 j)),integral_const,measureReal_univ_eq_one,one_smul,
    integral_finset_sum _ (fun j _ => mom.int6 j)] at g
  have b := sum_le_sum (s:=supp e) fun j _ => mom.mom6 j
  rw [sum_const,nsmul_eq_mul] at b
  have y := b.trans (mul_le_mul_of_nonneg_right
    (show ((supp e).card:ℝ) ≤ 4 by exact_mod_cast supp_le (membership h u)) mn)
  have k := (abs_integral_le_integral_abs (μ:=(P:Measure (Vec p))) (f:=atom n e)).trans
    (g.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl y) (by positivity)))
  exact (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n)).trans
    (by rw [←mul_assoc];exact mul_le_of_le_one_left (by positivity) ep)

end Cubic
end Osc
end HD44.Six
