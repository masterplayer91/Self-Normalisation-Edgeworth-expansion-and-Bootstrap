import HD44.RLevelFaceMeas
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

/-- A common Gaussian envelope on the inner ball. The absolute remainder
is converted to Gaussian decay using only the radius of that ball. -/
def ballBase (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) (θ s : Vec p)
    (M H G A : ℝ) :=
  exp ((H^2-G)*((I.card:ℝ)*Dsize n p)) +
    exp (MarkLF.quadratic Y (signDir s θ)/2 + A*I.card) *
      ((1+(4+2*M)^2)*(I.card:ℝ)^4*(HD44.budget n 0 W Y + ∑ j ∈ I,columnCost Y j))

theorem ballBase_nn (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) (θ s : Vec p)
    (M H G A : ℝ) : 0 ≤ ballBase Y W I θ s M H G A := by
  have bn := budget_pos (n:=n) (K:=0) le_rfl W Y
  have cn : 0 ≤ ∑ j ∈ I,columnCost Y j := sum_nonneg fun _ _ => cc_nn _ _
  unfold ballBase
  positivity

theorem ball_decay (hv : v ∈ innerBall n I H) (g G : ℝ) :
    exp (-G*((I.card:ℝ)*Dsize n p)) ≤
      exp ((H^2-G)*((I.card:ℝ)*Dsize n p)) * exp (-min g 1 * len I v^2) := by
  change len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) at hv
  have h := pow_le_pow_left₀ (show 0 ≤ len I v from sqrt_nonneg _) hv 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (zero_le_one.trans size_lb)] at h
  rw [←exp_add,exp_le_exp]
  linarith only [h,mul_le_mul_of_nonneg_right (min_le_right g 1) (sq_nonneg (len I v))]

theorem ball_major (hp : ∀ j ∈ I,1 ≤ θ j)
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g)
    (hv : v ∈ innerBall n I H) (x : Vec p) (σ : ℝ) :
    ‖signedTransform Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v -
      centeredWave Y q t s θ x ν I σ v‖ ≤
      tiltPrice I θ x σ * ballBase Y W I θ s M H G A * exp (-min g 1*len I v^2) := by
  rw [signedTransform,Uniform.Cubic.inversion,centeredWave,←mul_assoc,←mul_sub,norm_mul,mul_assoc]
  refine mul_le_mul (tiltWeight_price hp x σ v) ((est v hv).trans ?_)
    (norm_nonneg _) (tiltPrice_nn hp x σ)
  rw [ballBase,add_mul _ _ (exp _)]
  refine add_le_add (ball_decay hv g G) ?_
  rw [mul_right_comm _ _ (exp _),←exp_add]
  have bn := budget_pos (n:=n) (K:=0) le_rfl W Y
  have cn : 0 ≤ ∑ j ∈ I,columnCost Y j := sum_nonneg fun _ _ => cc_nn _ _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left g 1) (sq_nonneg (len I v))]

def ballError (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) (θ s x : Vec p)
    (σ M H G A g : ℝ) :=
  tiltPrice I θ x σ * ballBase Y W I θ s M H G A * (√(Real.pi / min g 1))^I.card

end HD44.Six.Counts.SparseRank.TrialPoly
