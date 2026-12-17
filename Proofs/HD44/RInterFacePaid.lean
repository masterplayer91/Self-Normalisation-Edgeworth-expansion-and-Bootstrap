import HD44.RInterFaceUniform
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

variable {F : Mat p} {R : ℝ}

/-- Insert the actual signed tilts appearing in the low-frequency
comparison and discharge the coefficient hypotheses from marked rank prices. -/
theorem FaceControl.from_raw
    (f : FaceControl M κ K L G H
      (maxAllowance (Winner.inverseCost η T) B (5 * fittedOutputPrice η T) T) R g τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y)
    (raw : RawMarkedPrices Y q t wt B)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    {Θ : (I → Bool) → Vec p} (ht : Tilts n I L Θ) (u : I → Bool) :
    FittedFaceEstimate Y q t wt ν I (Θ u) (selectSigns I u) M H G R g := by
  have pc := output_marked_prices mn ep kp ku law loc lo rs pa ok raw
  have ctrl := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  have bn : 0 ≤ B :=
    ((frame (ι:=Coord p) q 0 (fun _ => le_rfl)).pos (0,level Y q t 0) 3 true (rawRank Y)).trans
      raw.center.1
  have hb := marked_center_faces ctrl loc bn (mul_nonneg (by norm_num)
    (fittedOutputPrice_nn η loc.Ap)) pc I
  exact f n p rate P Y law.std law.spec ok.1 ν hv I ne io (Θ u) (selectSigns I u)
    (ht u).1 (ht u).2.2 (select_abs I u) q t C wt hb

/-- Same estimate for the concrete center block hypotheses used by TrialData. -/
theorem FaceControl.from_blocks
    (f : FaceControl M κ K L G H (markedFacePrice η T K B M κ) R g τ)
    (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : wt.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t B) (cb : CenterBlocks Y (trim Y) q t B)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    {Θ : (I → Bool) → Vec p} (ht : Tilts n I L Θ) (u : I → Bool) :
    FittedFaceEstimate Y q t wt ν I (Θ u) (selectSigns I u) M H G R g := by
  have hb := paid_faces mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb I
  exact f n p rate P Y law.std law.spec ok.1 ν hv I ne io (Θ u) (selectSigns I u)
    (ht u).1 (ht u).2.2 (select_abs I u) q t C wt hb

end HD44.Six.Counts.SparseRank.TrialPoly
