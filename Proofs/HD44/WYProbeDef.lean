import HD44.WYRows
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

def wave4 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  let a := amp Y I s θ v
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  let P := scatter1 Y z
  let Q := scatter2 Y z
  gaussianWave Y I κ u x v * c4 (a i) (P i) (Q i i)

def wave33 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i j : Fin n) (u : I → Bool) (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  let a := amp Y I s θ v
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  let P := scatter1 Y z
  let Q := scatter2 Y z
  gaussianWave Y I κ u x v * c33 (a i) (a j) (P i) (P j) (Q i j+Q j i)

def wave22 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  let a := amp Y I s θ v
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  let P := scatter1 Y z
  let Q := scatter2 Y z
  gaussianWave Y I κ u x v * c22 (a i) (P i) (Q i i)


end HD44.Six.Counts.SparseRank.Tiles
