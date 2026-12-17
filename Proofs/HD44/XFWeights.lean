import HD44.XModel
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

end Annulus
open Correction Osc.Cubic.Observed
open Uniform.Cubic (signDir)
open TrialPoly (Coord covar)
structure FaceBounds {p : ℕ} [NeZero p] (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p)
    (q a : ℝ) (θ d s : Vec p) (C : ℝ) (k : ℕ) : Prop where
  num : ∑ j, ‖numArg n (signDir s θ) (signDir s d) j‖ ≤ C*k
  mass : ∑ g, ‖faceCoef P n q a θ d g‖ ≤ C*k
  one : (∑ i, ‖faceCoef P n q a θ d (.inl ![covar i]) - baseOne n F q a θ d i‖)
    ≤ C*k*eps n p^2
  two : (∑ i, ∑ j, ‖faceCoef P n q a θ d (.inr (.inl ![covar i,covar j])) -
    baseTwo n F q a θ d i j‖) ≤ C*k*eps n p^2
  third1 : (∑ i, if SingleThird ![i] then ‖faceCoef P n q a θ d (.inl ![i])‖ else 0)
    ≤ C*k*eps n p
  third2 : (∑ i, ∑ j, if SingleThird ![i,j] then
    ‖faceCoef P n q a θ d (.inr (.inl ![i,j]))‖ else 0) ≤ C*k*eps n p
namespace Annulus

end Annulus
end HD44.Six.Counts.SparseRank.Pop
