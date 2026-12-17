import HD44.RInterOutputMarked
import HD44.RMassScale
import HD44.TrialPolyCenter
import HD44.SmoothProbe
import HD44.GuardChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {weight0 : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

def fittedOutputPrice (η T : ℝ) := outputPrice (Tilt.Jet.scaleFactor η T) T

def fittedCenterPrice (η T B : ℝ) :=
  maxAllowance (Winner.inverseCost η T) B (fittedOutputPrice η T) T

def fittedFourthPrice (η T B : ℝ) :=
  Frame.loss (Winner.inverseCost η T) B 4 * fittedOutputPrice η T

theorem fittedOutputPrice_nn (η : ℝ) (ht : 1 ≤ T) : 0 ≤ fittedOutputPrice η T :=
  outputPrice_nn (zero_le_one.trans (scaleFactor_one η ht)) ht

theorem fittedFourthPrice_nn (ep : 0 < η) (ht : 1 ≤ T) (bn : 0 ≤ B) :
    0 ≤ fittedFourthPrice η T B :=
  mul_nonneg (Frame.loss_nn (Winner.inv_pos ep (zero_lt_one.trans_le ht)).le bn 4)
    (fittedOutputPrice_nn η ht)

/-- At the center, the maximum unmarked orders suffice for all lower orders. -/
def RawCenterPrices (Y : Rows n p) (q t B : ℝ) :=
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  let y := ((0 : Arr p),level Y q t 0)
  d.cost y 3 true (rawRank Y) ≤ B ∧
    Dsize n p * horizontal d y 2 (rawRank Y) ≤ B*q^2

/-- Center estimates with a distinguished label, including the initial
horizontal derivative in the incidence charge. -/
def RawMarkedPrices (Y : Rows n p) (q t : ℝ) (weight0 : Weights p C) (B : ℝ) :=
  ∀ j l : Fin p, ∀ a : ℝ, ∀ ha : 0 ≤ a, a * (weight0.w l + if l=j then 1 else 0) ≤ 1 →
    let d := frame q (marking covar l a) (marking_nn covar l ha)
    let y := ((0 : Arr p),level Y q t 0)
    ∀ k : ℕ, k ≤ 2 →
      d.cost y (k+1) true (rawRank Y) ≤ B ∧
      Dsize n p * markedHorizontal d y k (rawRank Y) ≤ B*q^2

/-- The only rank-side input to the fourth derivative estimate along the
interpolation segment. -/
def RawFourthPrices (Y : Rows n p) (q t M : ℝ) (weight0 : Weights p C) (B : ℝ) :=
  ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
    ∀ v ∈ unitSeg, ∀ l : Fin p, ∀ a : ℝ, ∀ ha : 0 ≤ a,
    a * (weight0.w l + if l=j then 1 else 0) ≤ 1 →
    let d := frame q (marking covar l a) (marking_nn covar l ha)
    let x := v • direction Y ξ
    d.cost (x,level Y q t x) 4 true (rawRank Y) ≤ B

end HD44.Six.Counts.SparseRank.TrialPoly
