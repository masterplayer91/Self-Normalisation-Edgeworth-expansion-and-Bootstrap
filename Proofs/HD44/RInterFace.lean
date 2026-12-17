import HD44.RLevelFaceInputs
import HD44.RLevelFace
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
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

open Uniform.Cubic (faceWave On signDir contract faceScore extendI len blockTransform Tilts selectSigns select_abs)
open Wild45 (W₁ W₂)
variable {L G g τ : ℝ} {θ s₁ : Vec p} {ν : ProbabilityMeasure ℝ}

def radialTaylor (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (v : I → ℝ) :=
  trialTaylor Y q t s θ (fun j => extendI I v j / len I v) (len I v) ν

def FittedFaceEstimate (Y : Rows n p) (q t : ℝ) (wt : Weights p C)
    (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (θ s : Vec p) (M H G A g : ℝ) :=
  ∀ v : I → ℝ, len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) →
    ‖blockTransform Y (labels p) (coefficients n (chart Y q t)) s θ ν I v -
      radialTaylor Y q t s θ ν I v‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card) *
        ((1+(4+2*M)^2)*(I.card:ℝ)^4*(HD44.budget n 0 wt Y + ∑ j ∈ I,columnCost Y j))

end HD44.Six.Counts.SparseRank.TrialPoly
