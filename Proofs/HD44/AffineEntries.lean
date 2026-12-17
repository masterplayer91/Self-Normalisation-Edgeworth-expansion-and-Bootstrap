import HD44.BandBill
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

def single (j : Fin p) : Index p := fun k => if k=j then 1 else 0
theorem degree_single (j : Fin p) : deg (single j) = 1 := by
  simp [deg,single,apply_ite Fin.val]
theorem belongs (j : Fin p) : single j ∈ liftIndices p 4 :=
  mem_filter.mpr ⟨mem_univ _,by change 1 ≤ deg (single j) ∧ deg (single j) ≤ 4
                                rw [degree_single];decide⟩

theorem single_value (j : Fin p) (x : Vec p) : mono (single j) x = x j := by
  rw [mono,prod_eq_single j]
  · simp [single]
  · intro k _ ne; simp [single,ne]
  · simp

/-- Affine combinations of arbitrary empirical lifted coordinates. The jth
face cannot include its own linear numerator among the predictors. -/
def affineFace (n : ℕ) (a : Fin p → ℝ) (d : Fin p → Index p → ℝ) : Faces n p :=
  fun j x => a j + ∑ i,poly (d j) (clip n (x i))

theorem affine_meas (n : ℕ) [NeZero n] (a : Fin p → ℝ) (d : Fin p → Index p → ℝ) (j : Fin p) :
    Measurable (affineFace n a d j) :=
  measurable_const.add (Finset.measurable_sum _ (fun i _ =>
    (poly_meas (d j)).comp (clip_meas.comp (measurable_pi_apply i))))

def combine (n : ℕ) (j : Fin p) (s : ℝ) (α : Index p → ℝ) (e : Index p) :=
  (if e=single j then s/√(n:ℝ) else 0) - α e

theorem combined_signal (h : α (single j) = 0) (ss : |s|=1) :
    signal n (combine n j s α) := by
  unfold signal
  refine le_trans ?_ (single_le_sum (f:=fun e => combine n j s α e ^2)
    (fun e _ => sq_nonneg _) (belongs j))
  simp only [combine,if_true,h,sub_zero,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [←sq_abs s,ss,one_pow]

theorem combined_mass (hm : mass n α ≤ H) (ss : |s|=1) :
    mass n (combine n j s α) ≤ 1+H := by
  have bp := cut_pos (n:=n) (p:=p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := size_lb (n:=n) (p:=p)
  have h : |s/√(n:ℝ)| * cutoff n p ≤ 1 := by
    rw [abs_div,ss,abs_of_pos (sqrt_pos.mpr np),HD44.Six.cutoff]
    calc
      _ = 1/Dsize n p := by field_simp
      _ ≤ 1 := one_div_le_one_div_of_le zero_lt_one d |>.trans (by norm_num)
  have v (e : Index p) :
      |combine n j s α e| * cutoff n p ^deg e ≤
        (if e=single j then |s/√(n:ℝ)| * cutoff n p else 0)+|α e| * cutoff n p ^deg e := by
    by_cases u : e=single j
    · subst e
      simp only [combine,if_true,degree_single,pow_one,←add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) bp.le
    simp [combine,u]
  unfold mass at *
  refine (sum_le_sum (s:=liftIndices p 4) (fun e _ => v e)).trans ?_
  rw [sum_add_distrib,Finset.sum_ite_eq',if_pos (belongs j)]
  exact add_le_add h hm

theorem poly_combined (n : ℕ) (s : ℝ) (j : Fin p) (α : Index p → ℝ) (x : Vec p) :
    poly (combine n j s α) x = (s/√(n:ℝ))*x j - poly α x := by
  simp only [poly,combine,sub_mul,sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',if_pos (belongs j),single_value]

theorem is_additive (a : Fin p → ℝ) (d : Fin p → Index p → ℝ)
    (nz : ∀ j, d j (single j) = 0) (hm : ∀ j, mass n (d j) ≤ H) :
    Additive (affineFace n a d) (1+H) := by
  intro j s ss
  refine ⟨combine n j s (d j), -a j, combined_mass (hm j) ss, combined_signal (nz j) ss,?_⟩
  intro x
  simp_rw [poly_combined,sum_sub_distrib,←mul_sum]
  unfold signed affineFace trim clip
  ring
end Osc
end HD44.Six
