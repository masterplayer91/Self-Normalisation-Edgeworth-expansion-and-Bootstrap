import HD44.CubicGate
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

def coeff (B H : ℝ) := 3*B*(32*H+B) + 48*H
variable {y : Rows n p}

theorem pair_cost {l h : Fin n} (bn : 0 ≤ B) (hn : 0 ≤ H)
    (w : (∑ r,|d.w r|) ≤ B) (hx : d.base x B)
    (u : d.moved x y l H) (v : d.moved x y h H) :
    |d.pair x y l h| ≤ coeff B H * (mu n p ^ 2)^2 / √(Dsize n p) := by
  rw [pair,abs_div,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have g (r : Fin d.count) :
      |d.w r * (3*d.value x r) * d.diff x y r l * d.diff x y r h| ≤
      3*B*(|d.w r| * |d.diff x y r l| * |d.diff x y r h|) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul_of_nonneg_right (hx r)
      (show 0 ≤ 3*|d.w r| * |d.diff x y r l| * |d.diff x y r h| by positivity)]
  apply (sum_le_sum (fun r _ => g r)).trans
  rw [←mul_sum]
  have mp := mu_pos (n:=n) (p:=p)
  have b := sum_le_sum (s:=univ) (fun r _ => mul_le_mul_of_nonneg_left
    (tri_le _ _ _ (abs_nonneg (d.diff x y r l)) (abs_nonneg (d.diff x y r h))
      (sq_nonneg (mu n p))) (abs_nonneg (d.w r)))
  simp only [mul_add,sum_add_distrib,←mul_assoc,←sum_mul] at b
  have c : ∑ r, |d.w r| * |d.diff x y r l| * |d.diff x y r h| ≤
      (32*H+B)*(mu n p ^ 2)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < mu n p^2)
    unfold moved at u v
    linarith only [b,u,v,mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (mu n p^2)^3)]
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 3*B),
    show 0 ≤ 48*H*(mu n p^2)^2 by positivity]

theorem tri_price {l h g : Fin n} (bn : 0 ≤ B) (hn : 0 ≤ H)
    (u : d.moved x y l H) (v : d.moved x y h H) (w : d.moved x y g H) :
    |d.tri x y l h g| ≤ coeff B H * (mu n p ^ 2)^3 / √(Dsize n p) := by
  refine (d.tri_cost u v w).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sqrt_nonneg _))
  unfold coeff;exact le_add_of_nonneg_left (by positivity)

end Cubic
end Osc
end HD44.Six
