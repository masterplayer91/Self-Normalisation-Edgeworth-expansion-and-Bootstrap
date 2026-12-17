import HD44.WXMeas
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

def polyWave (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool)
    (x v : I → ℝ) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  contracted Y q t θ I v (fun _ f =>
    symbolValue (r:ℂ) (amp Y I s θ v) (markList Y (MarkLF.place faceLabels f)))

def gaussianWave (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool)
    (x v : I → ℝ) : ℂ :=
  (gaussEnvelope Y I κ u x : ℂ) * (exp (-(∑ l,(∑ j : I,
    (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2) : ℂ)

end HD44.Six.Counts.SparseRank.Tiles
