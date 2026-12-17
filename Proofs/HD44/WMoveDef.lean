import HD44.SComplete
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Osc.Cubic.Observed
open TrialPoly (pulse)
variable [NeZero n] [NeZero p]
variable {D : Rows p p} {x₀ : Slot p → ℝ} {j : Fin p} {a t s H J b r : ℝ}
  {W : Weights p C} {L : Fin k → Fin p → Params p} {diag : Bool}

def moveBase (η M _K T κ : ℝ) :=
  Frame.tenPrice (Canon.wordPrice η T (4/κ)) * fittedBase M T κ

def moveLoss (η M K T κ : ℝ) :=
  Frame.loss (Winner.inverseCost η T) (Counts.price K T (moveBase η M K T κ)+1) 10

def moveScale (η M K T κ : ℝ) :=
  max 1 ((√T)^6 * Winner.inverseCost η T * moveLoss η M K T κ * 2)

def moveCore (η M K T κ : ℝ) :=
  moveScale η M K T κ * moveBase η M K T κ

def moveFourth := 1 + |Wild45.raw Wild45.W₁ 4| + |Wild45.raw Wild45.W₂ 4|

def moveCoefficient (η M K T κ : ℝ) :=
  max 1 (moveFourth * moveCore η M K T κ)

def movePrice (η M K T κ : ℝ) := 12 * moveCoefficient η M K T κ

theorem movePrice_one (η M K T κ : ℝ) : 1 ≤ movePrice η M K T κ := by
  unfold movePrice moveCoefficient
  linarith [le_max_left (1:ℝ) (moveFourth * moveCore η M K T κ)]

theorem moveBase_one (kp : 0 < κ) (tp : 0 < T) (η M K : ℝ) : 1 ≤ moveBase η M K T κ :=
  one_le_mul_of_one_le_of_one_le (Frame.tenPrice_one (Canon.wordPrice_one _ _ _))
    (fittedBase_one kp tp.le M)

end HD44.Six.Counts.SparseRank.Tilt.Jet
