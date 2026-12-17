import HD44.WXPolynomialPair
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


/-- Explicit contraction by actual scatter degree. Two one-slot terms
contribute the polarized quadratic form with the Taylor coefficient 1/2.
Every word with three or more slots vanishes. -/
theorem polyWave_eq (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) (x v : I → ℝ) :
    let s := selectSigns I u
    let θ := canonicalTilt Y I s κ x
    let a := amp Y I s θ v
    let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
    polyWave Y q t r I κ u x v =
      1 + symbol0 (r:ℂ) a +
      (∑ b : Fin 1 → Coord p,z (.inl b)*symbol1 r a (quadMark Y (b 0))) +
      (∑ b : Fin 2 → Coord p,z (.inr (.inl b))*symbol2 r a
        (quadMark Y (b 0)) (quadMark Y (b 1))) +
      (1/2)*(∑ b : Fin 1 → Coord p,∑ c : Fin 1 → Coord p,
        z (.inl b)*z (.inl c)*symbol2 r a (quadMark Y (b 0)) (quadMark Y (c 0))) := by
  intro s θ a z
  exact WavePoly.total (Y:=Y) (r:=(r:ℂ)) (a:=a) (z:=z)

end HD44.Six.Counts.SparseRank.Tiles
