import HD44.WYGrowthSum
import HD44.WYSymbol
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

theorem poly_growth_from_mass (reg : Correction.Regular P M Y) (ne : I.Nonempty)
    (hv : ν = W₁ ∨ ν = W₂) (κ : ℝ) (u : I → Bool) (x v : I → ℝ)
    (mass : ∑ i, ‖MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I v) 1 i‖ ≤
        A * (I.card:ℝ) * (1+len I x+len I v)) :
    ‖polyWave Y q t (Wild45.raw ν 4) I κ u x v - 1‖ ≤
      growthPrice A (symbolPrice M κ)^I.card * (1+len I x+len I v)^9 := by
  unfold polyWave
  dsimp only
  refine contracted_growth ne (jointScale_one I x v) (symbolPrice_one M κ) mass _ ?_
  intro l _ f hf
  exact symbol_growth (κ:=κ) reg ne hv u x v (MarkLF.place faceLabels f) hf

end HD44.Six.Counts.SparseRank.Tiles
