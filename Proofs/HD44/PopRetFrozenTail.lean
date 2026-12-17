import HD44.PopRetTiltMGF
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


/-- Direct one-row exponential estimate, without splitting the block into
core and tail values. The admissible u includes kD/(2B). -/
theorem frozen_tail (Q : RowLaw p)
    (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (norm : ∀ j,(F j).Normalized n P A) (sc : ∀ j,(F j).Scale n P j B)
    (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (size : (I.card:ℝ) ≤ Dsize n p)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) (es : L*eps n p ≤ 1/64)
    (eu : eps n p ≤ 1)
    (un : 0 ≤ u) (us : u ≤ Dsize n p^2) (uc : u*B ≤ logInv n p * Dsize n p)
    (E : Set (Vec p)) (H R : ℝ) (m : ℕ) (V : ∀ j, Fin (F j).count → ℝ) :
    (sample Q m).real (broken n F V E (H+R) m) ≤
      (sample Q m).real (fullBase n F V H m)ᶜ +
      exp ((A+1)*Dsize n p + m*mgfBill n p u L B-u*R) := by
  obtain ⟨lo,hi⟩ := score_lower std mom ht tp ln size bd es eu
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have ep := eps_pos (n:=n) (p:=p)
  have cap (j : Fin p) (r : Fin (F j).count) (x : Vec p) :
      u * mu n p ^ 2 * exp (score n θ x + u * |(F j).row n r x|) ≤ 1 := by
    have v : u * |(F j).row n r x| ≤ logInv n p := by
      apply le_of_mul_le_mul_right _ dp
      linarith only [uc,mul_le_mul_of_nonneg_left ((sc j).bound r x) un]
    have w : u*mu n p^2 ≤ eps n p ^ 2 := by
      refine (mul_le_mul_of_nonneg_right us (sq_nonneg _)).trans_eq ?_
      rw [←mu_sq,eps];ring
    have e := exp_le_exp.mpr (add_le_add ((le_abs_self _).trans (bd x)) v)
    rw [exp_add (logInv n p),logInv,exp_neg,exp_log ep] at e
    exact (mul_le_mul w e (exp_nonneg _) (sq_nonneg _)).trans_eq (by field_simp; ring)
  have h (j : Fin p) (r : Fin (F j).count) :=
    row_mgf (F:=F) (r:=r) (sc j) ln bd lo hi un (cap j r)
  refine broken_probability Q norm (fun j r => (h j r).1) ?_ un E H R m V
  intro j r
  rw [eq]
  exact (h j r).2

end Osc.Retain
end HD44.Six
