import HD44.CubicForm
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

def diff (x y : Rows n p) (r : Fin d.count) (l : Fin n) :=
  d.row n r (y l) - d.row n r (x l)

def pair (x y : Rows n p) (l h : Fin n) :=
  -(∑ r, d.w r * (3*d.value x r) * d.diff x y r l * d.diff x y r h) / √(Dsize n p)
def tri (x y : Rows n p) (l h g : Fin n) :=
  -(∑ r, d.w r * d.diff x y r l * d.diff x y r h * d.diff x y r g) / √(Dsize n p)

theorem value_inc {x y : Rows n p} (ok : ∀ l, l ∉ S → y l = x l) (r : Fin d.count) :
    d.value y r = d.value x r + ∑ l ∈ S,d.diff x y r l := by
  have b : ∑ l ∈ S,d.diff x y r l = ∑ l,d.diff x y r l := by
    apply sum_subset (subset_univ _);intro l _ hn
    simp [diff,ok l hn]
  rw [b];unfold value diff;rw [sum_sub_distrib];ring

theorem pair_sum (x y : Rows n p) (S : Finset (Fin n)) :
    ∑ l ∈ S,∑ h ∈ S,d.pair x y l h =
      -(∑ r, d.w r * (3*d.value x r) * (∑ l ∈ S,d.diff x y r l)^2) / √(Dsize n p) := by
  simp only [pair,←sum_div,sum_neg_distrib]
  congr 2
  simp only [sq, mul_sum,Finset.sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2;ext h;rw [sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _;ring

theorem tri_sum (x y : Rows n p) (S : Finset (Fin n)) :
    ∑ l ∈ S,∑ h ∈ S,∑ g ∈ S,d.tri x y l h g =
      -(∑ r, d.w r * (∑ l ∈ S,d.diff x y r l)^3) / √(Dsize n p) := by
  simp only [tri,←sum_div,sum_neg_distrib]
  congr 2
  simp only [pow_succ,pow_zero,one_mul, mul_sum,Finset.sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext l;rw [sum_comm];arg 2;ext h;rw [sum_comm]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro g _
  apply sum_congr rfl;intro r _;ring

theorem linear_sum (x y : Rows n p) (S : Finset (Fin n)) :
    (∑ l ∈ S,(poly (d.grad x) (clip n (y l)) - poly (d.grad x) (clip n (x l)))) =
      (∑ r, d.w r * 3 * (d.value x r)^2 * (∑ l ∈ S,d.diff x y r l)) / √(Dsize n p) := by
  simp_rw [d.gradient,←sum_sub_distrib,←mul_sub]
  rw [sum_comm]
  simp only [slope,diff,←mul_sum,div_mul_eq_mul_div,←sum_div]

theorem change_face {x y : Rows n p} (ok : ∀ l, l ∉ S → y l = x l) :
    d.face x - d.face y =
      -(∑ l ∈ S,(poly (d.grad x) (clip n (y l)) - poly (d.grad x) (clip n (x l)))) +
      ((∑ l ∈ S,∑ h ∈ S,d.pair x y l h) +
       (∑ l ∈ S,∑ h ∈ S,∑ g ∈ S,d.tri x y l h g)) := by
  rw [d.pair_sum,d.tri_sum,d.linear_sum,face,face,add_sub_add_left_eq_sub,←sub_div,
    ←neg_div,←add_div,←add_div]
  congr 1
  simp only [←sum_neg_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [d.value_inc ok r]
  ring

end Cubic
end Osc
end HD44.Six
