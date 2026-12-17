import HD44.RDensityLocalTrial
import HD44.RBlockTrials
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (Labels)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ T V J q c₀ d₀ τ r : ℝ}
variable {I : Finset (Fin p)} {s θ d t e : Vec p} {F : Mat p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}


open TrialPoly
variable {t₀ α S η δ b ρ R₀ : ℝ} {W : Weights p C}

/-- Uniform fitted prices cover both the center and the interpolation
segment for every shifted trial. -/
theorem trial_spatial
    (red : SpatialReduction M κ K (trialR η M K T κ) T L G c₀ (levelFloor T/4) J τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t₀)
    (ok : good P M 1 δ W Y)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (ds : δ ≤ shiftLimit T (trialCost (trialS η M K T κ) M)) (ss : |σ| ≤ 1)
    (hv : ν = W₁ ∨ ν = W₂)
    (comp : SpatialTrial ν Y F W q α t₀ A M (trialS η M K T κ) T κ σ J L G c₀) :
    Nonempty (TrialKernel ν Y F W q α t₀ A M (trialS η M K T κ) T κ σ) := by
  obtain ⟨sb,cb⟩ := fitted_blocks mn ep kp ku law loc lo rs pa ok.1
  have seg := fitted_line mn ep kp ku law loc lo rs rl pa ok.1
  have bn := zero_le_one.trans (uniformPrice_one η κ loc.Ap)
  exact trial_from_spatial red rate mn ep kp ku law fac loc lo rs rl pa ok bn ba ap we sb cb seg
    (le_max_right _ _) (le_max_right _ _) (zero_le_one.trans (le_max_left _ _)) ds ss hv comp

end HD44.Six.Counts.SparseRank.Tiles
