import HD44.XCDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open TrialPoly (entryD)
def isThird : Slot p → Prop
  | .third _ _ _ => True
  | _ => False

def isCov : Slot p → Prop
  | .cov _ _ => True
  | _ => False

def SingleThird (u : Fin k → Slot p) : Prop :=
  ∃ i, isThird (u i) ∧ ∀ l, l ≠ i → isCov (u l)

structure ChartBounds (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (q a A : ℝ) : Prop where
  base (j : Fin p) : q * |baseLevel P n q a j -
      cut n (rowsOf F) q (a - tally n (popJet P n F q a))| ≤ A * goalRate n p
  raw (j : Fin p) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 3) :
    derivativeMass n (movingFace P n q a j) k ≤ A
  pure (j : Fin p) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 2) :
    √(Dsize n p) * (∑ u : Fin k → Coord p, |entryD (movingFace P n q a j) 0 k
      (fun i => TrialPoly.covar (u i)) - entryD (chart n F q a j) 0 k u|) ≤ A * eps n p ^ 2
  third (j : Fin p) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 2) :
    √(Dsize n p) * (∑ u : Fin k → Slot p, if SingleThird u then
      |entryD (movingFace P n q a j) 0 k u| else 0) ≤ A * eps n p

end HD44.Six.Counts.SparseRank.Pop
