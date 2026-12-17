import HD44.CubicAtoms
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

/-- The coefficients are normalized by mu to the monomial degree.
The sum is over a deterministic set of mixed monomials, without a
factor depending on the dimension. -/
structure Axis (n : ℕ) (α : Index p → ℝ) (A : ℝ) where
  w : Index p → ℝ
  one : 1 ≤ A
  l1 : ∑ e ∈ liftIndices p 4, |w e| ≤ A
  low : ∀ e, deg e < 2 → w e = 0
  eq : ∀ e, α e = w e * mu n p ^deg e

theorem cube_weights {I : Type*} (S : Finset I) (w X : I → ℝ)
    (ap : 0 < A) (h : ∑ i ∈ S, |w i| ≤ A) :
    |∑ i ∈ S, w i*X i|^3 ≤ A^2 * (∑ i ∈ S, |w i| * |X i|^3) := by
  let t := (∑ i ∈ S, |w i| * |X i|)/A
  have tp : 0 ≤ t := div_nonneg (sum_nonneg fun _ _ => by positivity) ap.le
  have s : ∑ i ∈ S, |w i| * |X i| = t*A := (div_mul_cancel₀ _ ap.ne').symm
  have k (i : I) : 3*t^2*(|w i| * |X i|) ≤ |w i| * |X i|^3 + 2*t^3* |w i| := by
    linarith only [mul_nonneg (abs_nonneg (w i))
      (mul_nonneg (sq_nonneg (|X i|-t)) (show 0 ≤ |X i|+2*t by positivity))]
  have u := sum_le_sum (s:=S) fun i _ => k i
  rw [sum_add_distrib,←mul_sum,←mul_sum,s] at u
  have z : t^3*A ≤ ∑ i ∈ S, |w i| * |X i|^3 := by
    linarith only [u,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t^3)]
  have a : |∑ i ∈ S,w i*X i| ≤ t*A := by
    rw [←s];simpa only [abs_mul] using abs_sum_le_sum_abs (fun i => w i*X i) S
  apply (pow_le_pow_left₀ (abs_nonneg _) a 3).trans
  exact le_trans (by ring_nf;exact le_rfl : (t*A)^3 ≤ A^2*(t^3*A))
    (mul_le_mul_of_nonneg_left z (sq_nonneg _))

variable (ax : Axis n α A)
include ax

theorem atom_mass :
    Dsize n p * mass n α ≤ A := by
  unfold mass;rw [mul_sum]
  apply le_trans _ ax.l1
  apply sum_le_sum
  intro e he
  rw [ax.eq,abs_mul,abs_pow,abs_of_pos (mu_pos (n:=n) (p:=p))]
  by_cases h : 2 ≤ deg e
  · have u := mul_le_mul_of_nonneg_left (atom_scale n p h) (abs_nonneg (ax.w e))
    rw [mul_pow] at u; linarith only [u]
  simp [ax.low e (lt_of_not_ge h)]

theorem atom_cap (x : Vec p) :
    Dsize n p * |poly α (clip n x)| ≤ A := by
  have g : |poly α (clip n x)| ≤ mass n α := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro e _
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (mono_cap n e x) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left g (zero_le_one.trans size_lb)).trans (atom_mass ax)

theorem atom_cube (x : Vec p) :
    |poly α (clip n x)|^3 ≤ A^2 * ∑ e ∈ liftIndices p 4,
      |ax.w e| * ((mu n p ^2)^3 * (∑ j ∈ supp e, x j ^6)) := by
  have eq : poly α (clip n x) = ∑ e ∈ liftIndices p 4, ax.w e * atom n e x := by
    simp only [poly,atom,ax.eq,mul_assoc]
  rw [eq]
  refine (cube_weights _ ax.w (fun e => atom n e x) (zero_lt_one.trans_le ax.one) ax.l1).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sq_nonneg _))
  intro e _
  by_cases de : 2 ≤ deg e
  · exact mul_le_mul_of_nonneg_left (atom_cost n de x) (abs_nonneg _)
  simp [ax.low e (lt_of_not_ge de)]

end Cubic
end Osc
end HD44.Six
