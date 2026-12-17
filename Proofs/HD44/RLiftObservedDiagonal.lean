import HD44.RLiftObservedCore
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
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

def diagonalStart (P : RowLaw p) (n : ℕ) (j : Fin p) :=
  correl P j j + delta P n (.cov j j) / Dsize n p

theorem diagonal_affine (P : RowLaw p) (x : Slot p → ℝ) (j : Fin p) :
    scatter P n x j j / (n:ℝ) =
      diagonalStart P n j + 1 / Dsize n p * x (.cov j j) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [scatter,addCenter,diagonalStart,←mu_sq]
  have hp := mu_pos (n:=n) (p:=p)
  field_simp
  ring

theorem vertical_affine (P : RowLaw p) (j : Fin p) (y : Space p) :
    vertFace P n j y =
      y.2 * √(diagonalStart P n j + 1 / Dsize n p * y.1 (.cov j j)) := by
  rw [←diagonal_affine,vertFace,sqrt_div' _ (Nat.cast_nonneg n),mul_comm]

theorem diagonal_range (std : standardRows P)
    (eq : scatter P n x₀ = gram D) (cl : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2) (j : Fin p) :
    1/2 ≤ diagonalStart P n j + 1 / Dsize n p * x₀ (.cov j j) ∧
    diagonalStart P n j + 1 / Dsize n p * x₀ (.cov j j) ≤ 2 := by
  have z := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl j j)).trans small
  rw [(std j).2,abs_le] at z
  rw [←diagonal_affine,eq]
  constructor <;> linarith

theorem mark_diagonal {l : Fin p} (rn : 0 ≤ r)
    (small : r*(W.w l + if l=j then 1 else 0) ≤ 1) : mark l r (.cov j j) ≤ 4 := by
  have h : ∀ i, (Slot.cov j j).lab i = j := by intro i;fin_cases i <;> rfl
  by_cases hl : j = l
  · subst l
    rw [if_pos rfl] at small
    have t := mul_nonneg rn (W.nn j)
    simp only [mark,h,if_pos rfl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith
  · simp [mark,h,hl]

end Observed
end Cubic
end Osc
end HD44.Six
