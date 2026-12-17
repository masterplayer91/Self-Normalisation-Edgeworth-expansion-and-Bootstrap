import HD44.RInterFaceRadial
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

/-- Uniform over the dimensions and every choice of admissible tilts and
signs, with a single decay constant and smallness threshold. -/
def FaceControl (M κ K L G H B A g τ : ℝ) :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → (∀ j, |s j| = 1) →
    ∀ (q t C : ℝ) (wt : Weights p C), FaceBounds n (chart Y q t) I wt B →
      FittedFaceEstimate Y q t wt ν I θ s M H G A g

theorem face_control (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (gn : 0 ≤ G) (hn : 0 ≤ H) (bn : 0 ≤ B) :
    ∃ A g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧ FaceControl M κ K L G H B A g τ := by
  obtain ⟨A,g,gp,τ,tt,f⟩ := trial_face_estimate mn kp kn ln gn hn bn
  refine ⟨A,g,gp,τ,tt,?_⟩
  intro n p hn' hp' rate P Y std spec des ν hv I ne io θ s ht tp ss q t C wt hb v vb
  obtain ⟨d,hd,unit,blk,tay⟩ := trial_radial ne Y q t s θ ν v
  rw [blk,tay]
  exact f n p rate P Y std spec des ν hv I ne io θ d s ht tp hd unit ss
    (len I v) (sqrt_nonneg _) vb q t C wt hb

theorem face_price_nn (ep : 0 < η) (ht : 1 ≤ T) (bn : 0 ≤ B) :
    0 ≤ maxAllowance (Winner.inverseCost η T) B (5 * fittedOutputPrice η T) T := by
  have an := (Winner.inv_pos ep (zero_lt_one.trans_le ht)).le
  have hn := fittedOutputPrice_nn η ht
  refine le_max_of_le_left ?_
  unfold allowance scaleFactor
  have p := Frame.loss_nn an bn 0
  have h := Frame.inv_nn an bn 0
  positivity

theorem markedFacePrice_nn (ep : 0 < η) (ht : 1 ≤ T) (K B M κ : ℝ) :
    0 ≤ markedFacePrice η T K B M κ :=
  face_price_nn ep ht (add_nonneg (exp_pos _).le zero_le_one)

theorem paid_face_control (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (ht : 1 ≤ T) (ln : 0 ≤ L) (gn : 0 ≤ G) (hn : 0 ≤ H) (B : ℝ) :
    ∃ A g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
      FaceControl M κ K L G H (markedFacePrice η T K B M κ) A g τ :=
  face_control mn kp ku.le ln gn hn (markedFacePrice_nn ep ht K B M κ)

end HD44.Six.Counts.SparseRank.TrialPoly
