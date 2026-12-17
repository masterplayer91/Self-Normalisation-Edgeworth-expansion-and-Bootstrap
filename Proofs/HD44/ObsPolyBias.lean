import HD44.KernelPaths
import HD44.CenterCost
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

set_option linter.unusedSectionVars false
namespace Observed
theorem scale_bias_exact :
    (n:ℝ) * (mu n p ^ 2 * (HD44.Six.cutoff n p ^ 2 * widthScale n p)) ≤ goalRate n p := by
  have dp := size_lb (n:=n) (p:=p)
  have g := mu_cut n p
  rw [mul_pow] at g
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have t := zero_lt_one.trans_le dp
  have e : (n:ℝ)*widthScale n p = goalRate n p := by unfold widthScale goalRate;field_simp;ring
  apply le_of_mul_le_mul_right _ t
  calc
    _ = (mu n p^2 * HD44.Six.cutoff n p^2 * Dsize n p) * ((n:ℝ)*widthScale n p) := by ring
    _ ≤ _ := by rw [g,e,one_mul];exact le_mul_of_one_le_right goal_pos.le dp

include mn mom
theorem cov_bias (n : ℕ) [NeZero n] (h : deg e = 2) (j k : Fin p)
    (repr : ∀ x, mono e x = x j*x k) :
    |-(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂(P:Measure (Vec p)))| ≤ goalRate n p*(4*M) := by
  have l : 2 ≤ deg e := h.ge
  have u : deg e ≤ 4 := by omega
  have he := membership l u
  let f := fun x : Vec p => mu n p^2 * (x j*x k)
  let μ := (P:Measure (Vec p))
  have a : Integrable f μ := (pair_int mom j k).const_mul _
  have b := atom_int P n l u
  have m (x : Vec p) : |f x - atom n e x| ≤ mu n p^2 * err n e x := by
    rw [atom,h,show f x = mu n p^2 * mono e x by rw [repr],
      ←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mono_loss n x he) (sq_nonneg _)
  have i : Integrable (err n e) μ :=
    ((integrable_finset_sum _ (fun j _ => mom.int6 j)).const_mul _).const_mul _
  have z := (abs_integral_le_integral_abs (μ:=μ) (f:=fun x => f x - atom n e x)).trans
    (integral_mono (a.sub b).abs (i.const_mul _) m)
  rw [integral_sub a b] at z
  have af : (∫ x,f x ∂μ) = mu n p^2 * correl P j k := by
    unfold f;rw [integral_const_mul];rfl
  have c : (∫ x,err n e x ∂μ) ≤ HD44.Six.cutoff n p^2 * (widthScale n p*(4*M)) := by
    unfold err μ
    rw [h,integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _ => mom.int6 j)]
    have s := sum_le_sum (s:=supp e) fun j _ => mom.mom6 j
    rw [sum_const,nsmul_eq_mul] at s
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (s.trans (mul_le_mul_of_nonneg_right
        (show ((supp e).card:ℝ) ≤ 4 by exact_mod_cast supp_le he) mn))
      (by unfold widthScale;positivity)) (sq_nonneg _)
  rw [af,integral_const_mul] at z
  have y := mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))) (Nat.cast_nonneg n)
  have f' := mul_le_mul_of_nonneg_right (scale_bias_exact (n:=n) (p:=p)) (show 0 ≤ 4*M by positivity)
  change |-(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂μ)| ≤ _
  rw [show -(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂μ) =
    -((n:ℝ)*(mu n p^2*correl P j k - (∫ x,atom n e x ∂μ))) by ring,
    abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
  linarith only [y,f']


theorem high_bias (rs : goalRate n p ≤ 1) (l : 3 ≤ deg e) (u : deg e ≤ 4) :
    |(n:ℝ)*(∫ x,atom n e x ∂(P:Measure (Vec p)))| ≤ eps n p * (1+4*M) := by
  have h : 2 ≤ deg e := by omega
  rw [abs_mul,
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
    (by rw [←mul_assoc];exact le_rfl)


end Observed
end Cubic
end Osc
end HD44.Six
