import HD44.WYRowsSecond
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


/-- The nonconstant part of the fourth-order expansion, written as
individual rows and ordered row pairs. The mixed covariance contribution
uses both index orders, including when the indices coincide. -/
theorem polyWave_rows (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt Y I s κ x
    let a := amp Y I s θ v
    let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
    let P := scatter1 Y z
    let Q := scatter2 Y z
    polyWave Y q t r I κ u x v - 1 =
      (r:ℂ)*(∑ i,c4 (a i) (P i) (Q i i)) +
      (1/2)*(∑ i,∑ j,c33 (a i) (a j) (P i) (P j) (Q i j+Q j i)) -
      ∑ i,c22 (a i) (P i) (Q i i) := by
  intro s θ a z P Q
  rw [polyWave_eq,RowSum.one,RowSum.two,RowSum.pair]
  exact RowSum.assemble (r:ℂ) a P Q

end HD44.Six.Counts.SparseRank.Tiles
