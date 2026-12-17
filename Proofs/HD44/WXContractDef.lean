import HD44.WCoreTaylor
import HD44.WPoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}

/-- The Taylor polynomial after replacing each marked noise expectation by
its proposed approximation. The filtering is by total slot count. -/
def contractedWord (z : TrialPoly.Term p → ℂ)
    (approx : (l : ℕ) → (Fin l → TrialPoly.Term p) → ℂ)
    (l : ℕ) (f : Fin l → TrialPoly.Term p) : ℂ :=
  if Fintype.card (MarkLF.wordSlots faceDegree f) < 4 then
    (∏ i,z (f i)) * approx l f
  else 0

def contracted (Y : Rows n p) (q t : ℝ) (θ : Vec p) (I : Finset (Fin p)) (v : I → ℝ)
    (approx : (l : ℕ) → (Fin l → TrialPoly.Term p) → ℂ) : ℂ :=
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  ∑ l ∈ range 4, (∑ f,contractedWord z approx l f)/(l.factorial:ℂ)

def contractPrice (L H B C : ℝ) := C * exp (2*(B*(L+1+H)))

theorem contractPrice_nn (cn : 0 ≤ C) (L H B : ℝ) :
    0 ≤ contractPrice L H B C := mul_nonneg cn (exp_nonneg _)

end HD44.Six.Counts.SparseRank.Tiles
