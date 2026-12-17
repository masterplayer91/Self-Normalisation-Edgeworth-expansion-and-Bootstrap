import HD44.VTarget
import HD44.GradeRate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


def comp (n : ℕ) (j : Fin p) (x : Vec p) := mu n p * core (cutoff n p) (x j)

def raw (n : ℕ) (a : Fin p → ℂ) (x : Vec p) :=
  ∑ j, a j * (comp n j x : ℂ)

def num (P : RowLaw p) (n : ℕ) (a : Fin p → ℂ) (x : Vec p) :=
  raw n a x - ∫ y, raw n a y ∂(P : Measure (Vec p))

def degree : Slot p → ℕ
  | .cov _ _ => 2
  | .third _ _ _ => 3
  | .fourth _ _ _ _ => 4

def rawSlot (n : ℕ) (s : Slot p) (x : Vec p) :=
  match s with
  | .cov j k => comp n j x * comp n k x
  | .third j k l => comp n j x * (comp n k x * comp n l x)
  | .fourth j k l m => comp n j x * (comp n k x * comp n l x * comp n m x)

def centeredSlot (P : RowLaw p) (n : ℕ) (s : Slot p) (x : Vec p) :=
  rawSlot n s x - ∫ y, rawSlot n s y ∂(P : Measure (Vec p))

def mark (P : RowLaw p) (n : ℕ) (b : Slot p → ℂ) (d : ℕ) (x : Vec p) :=
  ∑ s, if degree s = d then b s * (centeredSlot P n s x : ℂ) else 0

def rawMark (n : ℕ) (b : Slot p → ℂ) (d : ℕ) (x : Vec p) :=
  ∑ s, if degree s = d then b s * (rawSlot n s x : ℂ) else 0

end HD44.Six.Counts.SparseRank.Pop
