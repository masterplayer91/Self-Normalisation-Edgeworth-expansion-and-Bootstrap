import HD44.RLevelFaceLow
import HD44.RInterFacePaid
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

/-- Remaining signed Gaussian matching and annulus obligations. Each inner
integral uses only words of total scatter degree below four. -/
def InnerComparison (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (W : Weights p C) (q α t A M S T κ σ j₀ L₀ c₀ H G R g : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let h := scaleB n p I.card j₀ q
    let x := center Y W q t S M σ
    let x₁ : Vec p := fun j => x j + 2*w
    let x₂ : Vec p := fun j => x j + -(2*w)
    let loss := A^(2*I.card) * (HD44.budget n 0 W Y + ∑ j ∈ I,columnCost Y j) *
      joint (table F q) I + exp (-b)/4
    let φ := fittedApprox ν Y q α t I
    ∃ θ₁ θ₂, Tilts n I L₀ θ₁ ∧ Tilts n I L₀ θ₂ ∧
      φ - loss + innerError Y q t W I θ₁ x₁ ν h c₀ M H G R g ≤
        innerSum Y q t I θ₁ x₁ ν h c₀ H ∧
      innerSum Y q t I θ₂ x₂ ν h c₀ H +
        innerError Y q t W I θ₂ x₂ ν h c₀ M H G R g ≤ φ + loss

theorem comparison_of_inner
    (ctl : FaceControl M κ K L₀ G H (markedFacePrice η T K B M κ) R g τ)
    (gp : 0 < g) (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y) (bn : 0 ≤ B)
    (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (sb : SegmentBlocks Y (trim Y) 0 q t B) (cb : CenterBlocks Y (trim Y) q t B)
    (hv : ν = W₁ ∨ ν = W₂) (jp : 1 ≤ j₀)
    (h : InnerComparison ν Y F W q α t A M S T κ σ j₀ L₀ c₀ H G R g) :
    Comparison ν Y F W q α t A M S T κ σ j₀ L₀ c₀ := by
  intro I ne io
  obtain ⟨θ₁,θ₂,h₁,h₂,e₁,e₂⟩ := h I ne io
  have sp : 0 < scaleB n p I.card j₀ q := by
    have ip : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
    have dp : 0 < Dsize n p := zero_lt_one.trans_le size_lb
    have qp := loc.sp
    have jp' := zero_lt_one.trans_le jp
    have rp := goal_pos (n:=n) (p:=p)
    unfold scaleB blurWidth Uniform.Cubic.heightB
    positivity
  have low {Θ : (I → Bool) → Vec p} (ht : Tilts n I L₀ Θ) :=
    absolute_inner hv ht sp gp
      (ctl.from_blocks rate mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb hv ne io ht)
  refine ⟨θ₁,θ₂,h₁,h₂,?_,?_⟩
  · exact (le_sub_iff_add_le.mpr e₁).trans (sub_le_comm.mp
      (by simpa only [neg_sub,neg_neg] using neg_le_neg (abs_le.mp (low h₁ (fun j => center Y W q t S M σ j + 2*blurWidth n p I.card q) c₀)).1))
  · exact (sub_le_iff_le_add'.mp
      (abs_le.mp (low h₂ (fun j => center Y W q t S M σ j + -(2*blurWidth n p I.card q)) c₀)).2).trans e₂

end HD44.Six.Counts.SparseRank.TrialPoly
