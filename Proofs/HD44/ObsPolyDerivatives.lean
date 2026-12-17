import HD44.TrialPolyLine
import HD44.ObsPolyTensor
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

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
variable {f : (Slot p → ℝ) → ℝ}
variable {ω : Weights p C} {Y : Rows n p}

/-- Positive-degree coefficients of √D times the third-order Taylor polynomial,
with all three orders indexed by a disjoint sum. -/
def jets (n : ℕ) (f : (Slot p → ℝ) → ℝ) : Tuple p → ℝ
  | .inl u => √(Dsize n p)*entryD f 0 1 u
  | .inr (.inl u) => √(Dsize n p)*entryD f 0 2 u/2
  | .inr (.inr u) => √(Dsize n p)*entryD f 0 3 u/6

def face (P : RowLaw p) (n : ℕ) (f : (Slot p → ℝ) → ℝ) :=
  tensor P n (f 0) (jets n f)

theorem one_product (P : RowLaw p) (Y : Rows n p) (u : Fin 1 → Slot p) :
    uProduct P Y (.inl u) = ∏ i,centered P Y (u i) := by
  simp [uProduct,labels,Fin.prod_univ_succ]

theorem two_product (P : RowLaw p) (Y : Rows n p) (u : Fin 2 → Slot p) :
    uProduct P Y (.inr (.inl u)) = ∏ i,centered P Y (u i) := by
  simp [uProduct,labels,Fin.prod_univ_succ]

theorem three_product (P : RowLaw p) (Y : Rows n p) (u : Fin 3 → Slot p) :
    uProduct P Y (.inr (.inr u)) = ∏ i,centered P Y (u i) := by
  simp [uProduct,labels,Fin.prod_univ_succ]

theorem face_eval (hf : ContDiffAt ℝ 4 f 0) (P : RowLaw p) (Y : Rows n p) :
    (face P n f).eval P Y = cubic (fun t : ℝ => f (t • centered P Y)) := by
  have dp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  rw [face,tensor_eval,line_cubic hf,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [jets,one_product,two_product,three_product,div_mul_eq_mul_div,
    mul_assoc,←mul_sum,←Finset.sum_div]
  field_simp
  ring

def derivativeMass (n : ℕ) (f : (Slot p → ℝ) → ℝ) (k : ℕ) :=
  √(Dsize n p) * ∑ u,|entryD f 0 k u|

theorem jets_bound (first : derivativeMass n f 1 ≤ A)
    (second : derivativeMass n f 2 ≤ A) (third : derivativeMass n f 3 ≤ A) :
    ∑ u, |jets n f u| ≤ 2*A := by
  unfold derivativeMass at first second third
  have ap := (show 0 ≤ √(Dsize n p) * ∑ u,|entryD f 0 1 u| by positivity).trans first
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [jets, abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    ←Finset.sum_div,←mul_sum]
  norm_num
  linarith only [first,second,third,ap]

end Observed
end Cubic
end Osc
end HD44.Six
