import HD44.CubicStrip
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

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

def atom (n : ℕ) (e : Index p) (x : Vec p) := mu n p ^deg e * mono e (clip n x)

theorem mu_cut (n p : ℕ) [NeZero n] [NeZero p] :
    (mu n p * HD44.Six.cutoff n p)^2 * Dsize n p = 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [HD44.Six.cutoff,mul_pow,div_pow,Real.sq_sqrt np.le]
  field_simp
  linarith only [congrArg (fun y => y*Dsize n p) (mu_sq (n:=n) (p:=p))]

theorem atom_scale (n p : ℕ) [NeZero n] [NeZero p] {l : ℕ} (h : 2 ≤ l) :
    Dsize n p * (mu n p * HD44.Six.cutoff n p)^l ≤ 1 := by
  have dp := size_lb (n:=n) (p:=p)
  have g := mu_cut n p
  have a : mu n p * HD44.Six.cutoff n p ≤ 1 := by
    nlinarith [le_mul_of_one_le_right (sq_nonneg (mu n p * HD44.Six.cutoff n p)) dp]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (mul_nonneg mu_pos.le cut_pos.le) a h) (zero_le_one.trans dp)).trans_eq
    ((mul_comm _ _).trans g)

theorem mono_cap (n : ℕ) [NeZero n] (e : Index p) (x : Vec p) :
    |mono e (clip n x)| ≤ HD44.Six.cutoff n p ^deg e := by
  rw [mono,Finset.abs_prod,deg,←Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (cap_core cut_pos.le _) _

theorem atom_cost (n : ℕ) [NeZero n] {e : Index p} (de : 2 ≤ deg e) (x : Vec p) :
    |atom n e x|^3 ≤ (mu n p ^ 2)^3 * (∑ j ∈ supp e, x j ^6) := by
  have ne : (supp e).Nonempty := by
    by_contra a
    have u (j : Fin p) : (e j:ℕ) = 0 := Nat.eq_zero_of_not_pos
      (fun h => a ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp [deg,u] at de
  obtain ⟨k,hk,hm⟩ := exists_max_image (supp e) (fun l => |clip n x l|) ne
  have v : |mono e (clip n x)| ≤ |clip n x k| ^ deg e := by
    rw [mono,Finset.abs_prod,deg,←Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    by_cases u : 0 < (e i:ℕ)
    · exact pow_le_pow_left₀ (abs_nonneg _) (hm i (mem_filter.mpr ⟨mem_univ i,u⟩)) _
    · simp [Nat.eq_zero_of_not_pos u]
  have mp := mu_pos (n:=n) (p:=p)
  have c : mu n p * |clip n x k| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (cap_core cut_pos.le (x k)) mp.le).trans ?_
    nlinarith only [mu_cut n p,le_mul_of_one_le_right (sq_nonneg (mu n p * HD44.Six.cutoff n p))
      (size_lb (n:=n) (p:=p)),sq_nonneg (mu n p * HD44.Six.cutoff n p -1)]
  have z : |atom n e x| ≤ (mu n p * |clip n x k|)^2 := by
    rw [atom,abs_mul,abs_of_nonneg (by positivity : 0 ≤ mu n p ^deg e)]
    refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ mu n p ^deg e)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_of_le_one (by positivity) c de
  apply (pow_le_pow_left₀ (abs_nonneg _) z 3).trans
  rw [mul_pow,mul_pow,←pow_mul (|clip n x k|),show 2*3=6 by rfl,Even.pow_abs (by decide : Even 6)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (single_le_sum (f:=fun j => x j ^ 6) (by intros;positivity) hk)
  unfold clip core;split
  · simpa using (show 0 ≤ x k ^6 by positivity)
  exact le_rfl

end Cubic
end Osc
end HD44.Six
