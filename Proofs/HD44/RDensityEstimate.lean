import HD44.RDensityEnergy
import HD44.RDensityIntegral
import HD44.RInterBallBound
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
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


open Uniform.Cubic (lowDensity density_identity)

variable {R U : ℝ}

/-- The loss is exponential only in the minor size. The spatial weight
is the Gaussian density factor with the determinant omitted. -/
theorem density_price (ne : I.Nonempty) (hon : On θ I) (th : Through Y I s θ x)
    (sm : σ^2/2 * ∑ i, θ i^2 ≤ U*I.card)
    (rate : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (un : 0 ≤ U) (pay : H^2 + U + 1 + R ≤ G)
    (wt : Weights p C) (M A : ℝ) :
    tileError Y wt I θ s x σ M H G A g ≤
      exp (-R*((I.card:ℝ)*Dsize n p)) +
      (ballFactor M A (exp U) g)^I.card * (HD44.budget n 0 wt Y + ∑ j ∈ I,columnCost Y j) *
        exp (-(∑ i,θ i*x i)/2) := by
  have price := weight_bound hon th sm
  have small : localWeight θ x σ * exp ((H^2-G)*((I.card:ℝ)*Dsize n p)) *
      (√(Real.pi / min g 1))^I.card ≤ exp (-R*((I.card:ℝ)*Dsize n p)) := by
    have vol : √(Real.pi / min g 1) ≤ exp (Dsize n p) := by
      linarith only [Osc.size_of_rate rate,Real.add_one_le_exp (Dsize n p)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) vol I.card)
      (by unfold localWeight;positivity)).trans ?_
    rw [localWeight,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
    have kd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) (zero_le_one.trans (size_lb (n:=n) (p:=p)))
    have inc := le_mul_of_one_le_right (mul_nonneg un (Nat.cast_nonneg (α:=ℝ) I.card))
      (size_lb (n:=n) (p:=p))
    linarith only [mul_le_mul_of_nonneg_right pay kd,nonneg_at hon th,inc,sm]
  let V := HD44.budget n 0 wt Y + ∑ j ∈ I,columnCost Y j
  let W := exp (-(∑ i,θ i*x i)/2)
  let X := MarkLF.quadratic Y (signDir s θ)/2
  let Z := √(Real.pi / min g 1)
  have vn : 0 ≤ V := add_nonneg (budget_pos (n:=n) (K:=0) le_rfl wt Y).le
    (sum_nonneg fun _ _ => cc_nn _ _)
  have wn : 0 ≤ W := (exp_pos _).le
  have zn : 0 ≤ Z := sqrt_nonneg _
  rw [tileError,ballBase,mul_add,add_mul]
  refine add_le_add small ?_
  change localWeight θ x σ * (exp (X + A * I.card) *
    ((1+(4+2*M)^2)*(I.card:ℝ)^4*V)) * Z^I.card ≤ _
  rw [exp_add]
  calc
    _ = (localWeight θ x σ * exp X) *
        (exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card * V) := by ring
    _ ≤ ((exp U)^I.card * W) * (exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card * V) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = ((exp U)^I.card * exp (A*I.card) * (1+(4+2*M)^2) * (I.card:ℝ)^4 * Z^I.card) * V * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ball_factor_bound ne (exp_pos U).le M A g) vn) wn


end HD44.Six.Counts.SparseRank.Tiles
