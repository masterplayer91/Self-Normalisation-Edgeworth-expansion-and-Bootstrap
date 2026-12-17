import HD44.RLevelFaceRaw
import HD44.RScoreBills
import HD44.RInterOutputIncidence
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

theorem paid_center (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t B) (cb : CenterBlocks Y (trim Y) q t B) :
    RawMarkedPrices Y q t W (Counts.price K T (B*fittedBase M T κ)+1) := by
  have ctrl := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  exact raw_marked_of_blocks ctrl sb cb
    (block_payments mn ep kp ku law fac loc lo rs cl pa bn ba ap we)

theorem paid_fourth (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K) (pa : padded η t)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (seg : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ v ∈ unitSeg,
      SegmentBlocks Y (interpolate Y ξ v) (v • direction Y ξ) q t B) :
    RawFourthPrices Y q t M W (Counts.price K T (B*fittedBase M T κ)+1) := by
  have reg := reg_of_limit mn ep law.std rl ok.1
  exact raw_fourth_of_blocks mn ep kp ku law loc lo rs pa reg seg
    (fun _ cl => block_payments mn ep kp ku law fac loc lo rs cl pa bn ba ap we)

def markedFacePrice (η T K B M κ : ℝ) :=
  maxAllowance (Winner.inverseCost η T) (Counts.price K T (B*fittedBase M T κ)+1)
    (5*fittedOutputPrice η T) T

theorem paid_faces (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t B) (cb : CenterBlocks Y (trim Y) q t B) (I : Finset (Fin p)) :
    FaceBounds n (chart Y q t) I W (markedFacePrice η T K B M κ) := by
  have h := paid_center mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb
  have pc := output_marked_prices mn ep kp ku law loc lo rs pa ok h
  have ctrl := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  exact marked_center_faces ctrl loc (add_nonneg (exp_pos _).le zero_le_one)
    (mul_nonneg (by norm_num) (fittedOutputPrice_nn η loc.Ap)) pc I

end HD44.Six.Counts.SparseRank.TrialPoly
