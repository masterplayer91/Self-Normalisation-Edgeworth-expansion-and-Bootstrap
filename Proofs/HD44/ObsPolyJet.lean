import HD44.ObsPolyMoment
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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

def fourSheet (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) : Counts.Sheet p :=
  truncateAt n (fun I => ∑ t, co4 n (scatter P n x) q a I t * (coord4 P n x t/mu n p^4))

def pairedSheet (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) : Counts.Sheet p :=
  truncateAt n (fun I => (1/2:ℝ) * ∑ t, co33 n (scatter P n x) q a I t *
    (coord33 P n x t/mu n p^6))

theorem four_sheet (P : RowLaw p) (h : Central n (trim Y) q η T a) :
    fourSheet P n q a (centered P Y) = fitFourth Y q a := by
  funext I
  simp only [fourSheet,fitFourth,h.fourth_eq,truncateAt,scatter_exact]
  by_cases hi : I.card ≤ order n p
  · simp only [hi,if_true,Jet.fourth_tensor h hi]
    rw [sum_comm (f:=fun i t => Jet.coef4 n (trim Y) q a I t * Jet.mon4 (trim Y i) t)]
    apply sum_congr rfl
    intro t _
    rw [←mul_sum,Jet.sum_single,coord4_exact,co4,response_gram]
    rfl
  · simp [hi]

theorem paired_sheet (P : RowLaw p) (h : Central n (trim Y) q η T a) :
    pairedSheet P n q a (centered P Y) = fitThird Y q a := by
  funext I
  simp only [pairedSheet,fitThird,h.paired_eq,truncateAt,scatter_exact]
  by_cases hi : I.card ≤ order n p
  · simp only [hi,if_true,Jet.paired_tensor h hi]
    have swap (i : Fin n) :
        ∑ j, ∑ t, Jet.coef33 n (trim Y) q a I t * Jet.mon6 (trim Y i) (trim Y j) t =
        ∑ t, ∑ j, Jet.coef33 n (trim Y) q a I t * Jet.mon6 (trim Y i) (trim Y j) t := sum_comm
    simp_rw [swap]
    congr 1
    rw [sum_comm (f:=fun i t => ∑ j,
      Jet.coef33 n (trim Y) q a I t * Jet.mon6 (trim Y i) (trim Y j) t)]
    apply sum_congr rfl
    intro t _
    simp_rw [←mul_sum,Jet.sum_paired,coord33_exact,co33,response_gram]
    rfl
  · simp [hi]

def correctionAt (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) :=
  tally n (fourSheet P n q a x) + tally n (pairedSheet P n q a x)

theorem correction_exact (P : RowLaw p) (h : Central n (trim Y) q η T a) :
    correctionAt P n q a (centered P Y) = jetH q a Y := by
  rw [correctionAt,four_sheet P h,paired_sheet P h,jetH,jetG]

def movingFace (P : RowLaw p) (n : ℕ) (q a : ℝ) (j : Fin p) (x : Slot p → ℝ) :=
  √(scatter P n x j j) / √(n:ℝ) *
    levelAt n (scatter P n x) q (a-correctionAt P n q a x)

theorem endpoint (P : RowLaw p) (h : Central n (trim Y) q η T a) (j : Fin p) :
    movingFace P n q a j (centered P Y) =
      height Y j * cut n (trim Y) q (a - jetH q a Y) := by
  rw [movingFace,correction_exact P h,scatter_exact,level_gram,height,norm_gram]

end Observed
end Cubic
end Osc
end HD44.Six
