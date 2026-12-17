import HD44.WYGrowthPoly
import HD44.WYScale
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
variable {P : RowLaw p} {j : ι → Coord p}

def polyPrice (M κ B : ℝ) := growthPrice (coefGrowth B κ) (symbolPrice M κ)

theorem polyPrice_one (M κ B : ℝ) : 1 ≤ polyPrice M κ B :=
  growthPrice_one _ (symbolPrice_one M κ)

/-- Global polynomial growth on the entire spatial and frequency space.
The marked covariance jet contributes at most degree six. The three
Taylor coefficients each contribute at most one additional degree. -/
theorem poly_growth (reg : Correction.Regular P M Y) (ne : I.Nonempty)
    (hv : ν = W₁ ∨ ν = W₂) (bn : 0 ≤ B)
    (ca : ∀ j, ∑ i, |coefficients n (TrialPoly.chart Y q t) j i| ≤ B)
    (κ : ℝ) (u : I → Bool) (x v : I → ℝ) :
    ‖polyWave Y q t (Wild45.raw ν 4) I κ u x v - 1‖ ≤
      polyPrice M κ B ^ I.card * (1+len I x+len I v)^9 :=
  poly_growth_from_mass reg ne hv κ u x v (coef_growth ne bn ca κ u x v)

end HD44.Six.Counts.SparseRank.Tiles
