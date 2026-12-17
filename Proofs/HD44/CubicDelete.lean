import HD44.CubicHigh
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

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

variable {l : Fin n}

theorem row_zero (n : ℕ) [NeZero n] (d : Cubic p) (r : Fin d.count) : d.row n r 0 = 0 := by
  have h : clip n (0:Vec p) = 0 := by ext j;simp [clip,core]
  unfold row poly
  rw [h]
  apply sum_eq_zero
  intro e he
  have z : mono e 0 = 0 := by
    simp only [mono,Pi.zero_apply,prod_pow_eq_pow_sum]
    exact zero_pow (Nat.ne_of_gt (mem_filter.mp he).2.1)
  rw [z,mul_zero]

theorem actual_increment (d : Cubic p) (x : Rows n p)
    (i k l : Fin n) (z : Vec p × Vec p) (r : Fin d.count) :
    |d.value (frozen i k z x) r - d.value (frozen i k z (setAt l x 0)) r| ≤
      |d.row n r (x l)| := by
  by_cases e : l=k ∨ l=i
  · rw [frozen_eq e,sub_self,abs_zero];exact abs_nonneg _
  have g : frozen i k z (setAt l x 0) = setAt l (frozen i k z x) 0 := by
    funext b
    by_cases h : b=l
    · subst b; simp [frozen,update2,setAt,(not_or.mp e).1,(not_or.mp e).2]
    simp [frozen,update2,setAt,h]
  have v : frozen i k z x l = x l := by simp [frozen,update2,setAt,(not_or.mp e).1,(not_or.mp e).2]
  rw [g,d.value_inc (S:={l}) (y:=setAt l (frozen i k z x) 0) (x:=frozen i k z x) (fun a hn => by
    simp [setAt,show a ≠ l by simpa using hn]) r,sum_singleton,diff,v,
      show setAt l (frozen i k z x) 0 l = 0 by simp [setAt],row_zero]
  simp

theorem cube_diff (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |a-b| ≤ t) :
    |a^3-b^3| ≤ 3*R^2*t := by
  have rp := (abs_nonneg _).trans ha
  rw [show a^3-b^3 = (a^2+a*b+b^2)*(a-b) by ring,abs_mul]
  apply mul_le_mul _ hc (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_pow,abs_pow]
  linarith only [mul_le_mul ha hb (abs_nonneg _) rp,pow_le_pow_left₀ (abs_nonneg _) ha 2,
    pow_le_pow_left₀ (abs_nonneg _) hb 2]

def priceRow (d : Cubic p) (n : ℕ) (v : Vec p) := ∑ r, |d.w r| * |d.row n r v|

include sc

theorem total_value (x : Rows n p) (r : Fin d.count) :
    |d.value x r| ≤ 3*B*n := by
  have bn := zero_le_one.trans sc.one
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  let m := ∫ v,d.row n r v ∂(P:Measure (Vec p))
  have h : |m| ≤ B := by
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one,one_mul]
      using (norm_integral_le_of_norm_le_const (μ:=(P:Measure (Vec p))) (ae_of_all _ (fun v =>
        show ‖d.row n r v‖ ≤ B by rw [Real.norm_eq_abs];exact cap sc r v)))
  have a : |∑ l, d.row n r (x l)| ≤ n*B := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l _ => cap sc r (x l))).trans_eq (by simp))
  have b := abs_sub (d.shift r + n*m) (n*m)
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)] at b
  unfold value
  apply (abs_add_le _ _).trans
  have u : |d.shift r + n*m| ≤ B := sc.center r
  linarith only [u,b,a,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),le_mul_of_one_le_left bn np]

theorem change (x : Rows n p) (i k l : Fin n) (z : Vec p × Vec p)
    (a : d.base (frozen i k z x) R) (rn : 0 ≤ R) :
    |d.face (frozen i k z x) - d.face (frozen i k z (setAt l x 0))| ≤
      3*(R+B)^2*d.priceRow n (x l)/√(Dsize n p) := by
  have bn := zero_le_one.trans sc.one
  rw [face,face,add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [priceRow,mul_sum]
  apply sum_le_sum
  intro r _
  have b := actual_increment d x i k l z r
  have c : |d.value (frozen i k z (setAt l x 0)) r| ≤ R+B := by
    have t := abs_sub (d.value (frozen i k z x) r) (d.value (frozen i k z x) r -
      d.value (frozen i k z (setAt l x 0)) r)
    rw [sub_sub_cancel] at t
    exact t.trans (add_le_add (a r) (b.trans (cap sc r _)))
  rw [←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (cube_diff ((a r).trans (le_add_of_nonneg_right bn)) c b)
    (abs_nonneg _)).trans_eq (by ring)

end Cubic
end Osc
end HD44.Six
