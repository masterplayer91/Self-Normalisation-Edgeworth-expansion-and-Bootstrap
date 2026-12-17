import HD44.RLevelFaceInputs
import HD44.RInterOutputFinal
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

/-- Complete the two derivative obligations of TrialData from fixed-level
minor estimates, leaving only the comparison of probability kernels. -/
theorem trial_of_blocks (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t B) (cb : CenterBlocks Y (trim Y) q t B)
    (seg : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ v ∈ unitSeg,
      SegmentBlocks Y (interpolate Y ξ v) (v • direction Y ξ) q t B)
    (rc : fittedCenterPrice η T (Counts.price K T (B*fittedBase M T κ)+1) ≤ R₀)
    (fs : fittedFourthPrice η T (Counts.price K T (B*fittedBase M T κ)+1) ≤ S)
    (cmp : Comparison ν Y F W q α t A M S T κ σ j₀ L₀ c₀) :
    TrialData ν Y F W q α t A M S T κ σ η R₀ j₀ L₀ c₀ := by
  have raw := paid_center mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb
  have fourth := paid_fourth mn ep kp ku law fac loc lo rs rl pa ok bn ba ap we seg
  have h := output_center_budget mn ep kp ku law loc lo rs pa ok
    (add_nonneg (exp_pos _).le zero_le_one) raw.center
  have h4 := output_fourth_budget mn ep kp ku law loc lo rs rl pa ok fourth
  exact ⟨fun j k hk hu => (h j k hk hu).trans rc,
    fun ξ hw hz j v hv l a ha hu => (h4 ξ hw hz j v hv l a ha hu).trans fs,cmp⟩

end HD44.Six.Counts.SparseRank.TrialPoly
