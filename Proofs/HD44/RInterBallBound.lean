import HD44.RInterBall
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

variable {F : Mat p} {x₁ : Vec p} {σ R U : ℝ}

/-- Deterministic part of the fitted error estimate. Only the relation
between the tilted Gaussian envelope and the joint tail is needed here. -/
theorem ballError_bound (ne : I.Nonempty) (un : 0 ≤ U)
    (rate : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (hp : ∀ j ∈ I,1 ≤ θ j)
    (hx : ∀ j ∈ I, 0 ≤ x₁ j) (sp : 0 ≤ σ) (su : σ ≤ 1)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (pay : H^2 + L + 1 + R ≤ G)
    (price : tiltPrice I θ x₁ σ * exp (MarkLF.quadratic Y (signDir s₁ θ)/2) ≤
      U^I.card * joint (table F q) I)
    (wt : Weights p C) (M A : ℝ) :
    ballError Y wt I θ s₁ x₁ σ M H G A g ≤
      exp (-R*((I.card:ℝ)*Dsize n p)) +
      (ballFactor M A U g)^I.card * (HD44.budget n 0 wt Y + ∑ j ∈ I,columnCost Y j) *
        joint (table F q) I := by
  let V := HD44.budget n 0 wt Y + ∑ j ∈ I,columnCost Y j
  let W := joint (table F q) I
  let X := MarkLF.quadratic Y (signDir s₁ θ)/2
  let Z := √(Real.pi / min g 1)
  have vn : 0 ≤ V := add_nonneg (budget_pos (n:=n) (K:=0) le_rfl wt Y).le
    (sum_nonneg fun _ _ => cc_nn _ _)
  have wn : 0 ≤ W := by rw [show W = _ from joint_eq F q I]; exact measureReal_nonneg
  have zn : 0 ≤ Z := sqrt_nonneg _
  rw [ballError,ballBase,mul_add,add_mul]
  refine add_le_add (ball_small rate hp hx sp su tp pay) ?_
  change tiltPrice I θ x₁ σ * (exp (X + A * I.card) *
    ((1+(4+2*M)^2)*(I.card:ℝ)^4*V)) * Z^I.card ≤ _
  rw [exp_add]
  calc
    _ = (tiltPrice I θ x₁ σ * exp X) *
        (exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card * V) := by ring
    _ ≤ (U^I.card * W) * (exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card * V) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = (U^I.card * exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card) * V * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ball_factor_bound ne un M A g) vn) wn

end HD44.Six.Counts.SparseRank.TrialPoly
