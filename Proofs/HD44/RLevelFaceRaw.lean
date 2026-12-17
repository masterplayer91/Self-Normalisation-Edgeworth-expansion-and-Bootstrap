import HD44.RLevelFaceRank
import HD44.RInterOutputDefs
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

theorem admissible_single (ha : 0 ≤ a) (hw : a * (wt.w r + if r=j then 1 else 0) ≤ 1) :
    a * wt.w r ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> norm_num)) ha) hw

theorem raw_marked_of_blocks (ctrl : Tilt.Central n (trim Y) q η T t)
    (sb : SegmentBlocks Y (trim Y) 0 q t H) (cb : CenterBlocks Y (trim Y) q t H)
    (pay : BlockSum (trim Y) q t H wt C) :
    RawMarkedPrices Y q t wt C := by
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  intro j r a ha hw
  dsimp only
  intro k hk
  have h := admissible_single ha hw
  refine ⟨?_,rank_center_horizontal eq ctrl cb pay ha h hk⟩
  exact le_trans (Frame.increase _ _ (show k+1 ≤ 4 by omega) _ _)
    (rank_segment_cost eq ctrl sb pay ha h)

variable {b ρ : ℝ}

theorem raw_fourth_of_blocks (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (reg : Correction.Regular P M Y)
    (sb : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ v ∈ unitSeg,
      SegmentBlocks Y (interpolate Y ξ v) (v • direction Y ξ) q t H)
    (pay : ∀ D : Rows n p, closeGram P M 4 D → BlockSum D q t H wt C) :
    RawFourthPrices Y q t M wt C := by
  intro ξ hw hz j v hv r a ha hu
  have ctrl := curve_central mn ep kp ku law loc lo rs pa reg hw hz hv
  have eq : scatterAt Y (v • direction Y ξ) = gram (interpolate Y ξ v) := by
    funext i l
    rw [scatter_direction,interpolate_gram Y ξ hv]
  exact rank_segment_cost eq ctrl (sb ξ hw hz v hv)
    (pay _ (close_curve reg hw hz hv)) ha (admissible_single ha hu)

end HD44.Six.Counts.SparseRank.TrialPoly
