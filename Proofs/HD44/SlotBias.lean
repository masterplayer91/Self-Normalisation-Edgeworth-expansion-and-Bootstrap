import HD44.SlotMean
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

theorem scale_bias (r : goalRate n p ≤ 1) :
    (n:ℝ) * (mu n p ^ 2 * (HD44.Six.cutoff n p ^ 2 * widthScale n p)) ≤ 1 := by
  have dp := size_lb (n:=n) (p:=p)
  have g := mu_cut n p
  rw [mul_pow] at g
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have t := zero_lt_one.trans_le dp
  have e : (n:ℝ)*widthScale n p = goalRate n p := by unfold widthScale goalRate;field_simp;ring
  apply le_of_mul_le_mul_right _ t
  calc
    _ = (mu n p^2 * HD44.Six.cutoff n p^2 * Dsize n p) * ((n:ℝ)*widthScale n p) := by ring
    _ ≤ _ := by rw [g,e,one_mul,one_mul];exact r.trans dp

include mn mom
theorem cov_center (r : goalRate n p ≤ 1) (h : deg e = 2) (j k : Fin p)
    (repr : ∀ x, mono e x = x j*x k) :
    (picked n e (-(mu n p^2)*(n*correl P j k))).Centered P n (1+4*M) := by
  have l : 2 ≤ deg e := h.ge
  have u : deg e ≤ 4 := by omega
  have he := membership l u
  refine ⟨picked_axis l u (by linarith) _,?_⟩
  simp only [picked_row l u]
  change |-(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂(P:Measure (Vec p)))| ≤ _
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
  have f' := mul_le_mul_of_nonneg_right (scale_bias r) (show 0 ≤ 4*M by positivity)
  change |-(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂μ)| ≤ _
  rw [show -(mu n p^2)*(n*correl P j k) + (n:ℝ)*(∫ x,atom n e x ∂μ) =
    -((n:ℝ)*(mu n p^2*correl P j k - (∫ x,atom n e x ∂μ))) by ring,
    abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
  linarith only [y,f']

end Cubic
end Osc
end HD44.Six
