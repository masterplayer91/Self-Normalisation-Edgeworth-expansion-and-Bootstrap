import HD44.RLevelFaceComparison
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

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}

open Uniform.Cubic (Tilts scaleB)
variable {R τ : ℝ}

/-- The fitted derivative estimates and the integrated inner expansion
supply the complete trial predicate under the displayed residual hypotheses. -/
theorem trial_of_inner
    (ctl : FaceControl M κ K L₀ G H (markedFacePrice η T K B M κ) R g τ)
    (gp : 0 < g) (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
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
    (hv : ν = W₁ ∨ ν = W₂) (jp : 1 ≤ j₀)
    (h : InnerComparison ν Y F W q α t A M S T κ σ j₀ L₀ c₀ H G R g) :
    TrialData ν Y F W q α t A M S T κ σ η R₀ j₀ L₀ c₀ :=
  trial_of_blocks mn ep kp ku law fac loc lo rs rl pa ok bn ba ap we sb cb seg rc fs
    (comparison_of_inner ctl gp rate mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb hv jp h)

end HD44.Six.Counts.SparseRank.TrialPoly
