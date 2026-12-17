import HD44.CubicDelta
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

def gate (n : ℕ) (H : ℝ) : Set (Vec p) :=
  {v | ∑ r, |d.w r| * |d.row n r v|^3 ≤ H * (mu n p ^ 2)^3}

theorem gate_m (n : ℕ) [NeZero n] (H : ℝ) : MeasurableSet (d.gate n H) :=
  measurableSet_le (Finset.measurable_sum _ (fun r _ =>
    measurable_const.mul ((d.row_m n r).abs.pow_const 3))) measurable_const

theorem delta_cap {y : Rows n p} {l : Fin n} (h : x l ∈ d.gate n H) (k : y l ∈ d.gate n H) :
    ∑ r, |d.w r| * |d.diff x y r l|^3 ≤ 16 * H * (mu n p ^2)^3 := by
  have z (a b : ℝ) : |a-b|^3 ≤ 8*(|a|^3 + |b|^3) := by
    have w : |a-b| ≤ 2 * max |a| |b| := by
      linarith [abs_sub a b,le_max_left |a| |b|,le_max_right |a| |b|]
    have u := pow_le_pow_left₀ (abs_nonneg _) w 3
    rcases max_choice |a| |b| with v|v <;> rw [v] at u <;>
      linarith only [u,show 0 ≤ |a|^3 by positivity,show 0 ≤ |b|^3 by positivity]
  have a := sum_le_sum (s:=univ) (fun r _ => mul_le_mul_of_nonneg_left
    (z (d.row n r (y l)) (d.row n r (x l))) (abs_nonneg (d.w r)))
  simp only [diff] at *
  unfold gate at h k; simp only [Set.mem_setOf_eq] at h k
  simp only [mul_left_comm |d.w _| (8:ℝ),mul_add, sum_add_distrib,←mul_sum] at a
  linarith only [a,h,k]

theorem tri_le (a b c : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c) :
    a*b*c ≤ a^3+b^3+c^3 := by
  let m := max (max a b) c
  have u : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
  have v : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  have w : c ≤ m := le_max_right _ _
  have g : a*b*c ≤ m^3 := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul u v bn (an.trans u)) w cn (sq_nonneg m |>.trans_eq (sq _))
  refine g.trans ?_
  dsimp [m]
  rcases max_choice (max a b) c with e|e <;> rw [e]
  · rcases max_choice a b with z|z <;> rw [z] <;>
      linarith only [show 0 ≤ a^3 by positivity,show 0 ≤ b^3 by positivity, show 0 ≤ c^3 by positivity]
  linarith only [show 0 ≤ a^3 by positivity,show 0 ≤ b^3 by positivity]

variable {y : Rows n p}
def moved (d : Cubic p) (x y : Rows n p) (l : Fin n) (H : ℝ) :=
  ∑ r, |d.w r| * |d.diff x y r l|^3 ≤ 16 * H * (mu n p ^2)^3

theorem tri_cost {l h g : Fin n} (u : d.moved x y l H) (v : d.moved x y h H)
    (w : d.moved x y g H) :
    |d.tri x y l h g| ≤ (48*H) * (mu n p ^ 2)^3 / √(Dsize n p) := by
  rw [tri,abs_div,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have a := sum_le_sum (s:=univ) (fun r _ => mul_le_mul_of_nonneg_left
    (tri_le _ _ _ (abs_nonneg (d.diff x y r l)) (abs_nonneg (d.diff x y r h))
      (abs_nonneg (d.diff x y r g))) (abs_nonneg (d.w r)))
  simp only [mul_add,sum_add_distrib,←mul_assoc] at a
  simp only [abs_mul]
  unfold moved at *
  linarith only [a,u,v,w]

end Cubic
end Osc
end HD44.Six
