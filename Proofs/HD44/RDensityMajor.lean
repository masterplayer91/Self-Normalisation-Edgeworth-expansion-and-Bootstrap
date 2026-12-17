import HD44.RLevelFaceLow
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

/-- A spatial tilt may be negative in any inactive tail coordinate. -/
def localWeight (θ x : Vec p) (σ : ℝ) :=
  exp (-(∑ i,θ i*x i)+σ^2/2*(∑ i,θ i^2))

def tileWave (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ : ℝ) :=
  fun v => prefactor I θ x σ v * radialTaylor Y q t s θ ν I v

theorem pre_weight (θ x : Vec p) (σ : ℝ) (v : I → ℝ) :
    ‖prefactor I θ x σ v‖ ≤ localWeight θ x σ := by
  rw [prefactor,Complex.norm_exp,Uniform.Cubic.pair,localWeight]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  apply exp_le_exp.mpr
  linarith only [mul_nonneg (sq_nonneg σ) (sq_nonneg (len I v))]
theorem spatial_major
    (est : FittedFaceEstimate Y q t W ν I θ s M H G A g)
    (hv : v ∈ innerBall n I H) (x : Vec p) (σ : ℝ) :
    ‖Uniform.Cubic.inversion Y (labels p) (coefficients n (chart Y q t)) s θ x ν I σ v -
      tileWave Y q t s θ x ν I σ v‖ ≤
      localWeight θ x σ * ballBase Y W I θ s M H G A * exp (-min g 1*len I v^2) := by
  rw [Uniform.Cubic.inversion,tileWave,←mul_sub,norm_mul,mul_assoc]
  refine mul_le_mul (pre_weight θ x σ v) ((est v hv).trans ?_)
    (norm_nonneg _) (exp_pos _ |>.le)
  rw [ballBase,add_mul _ _ (exp _)]
  refine add_le_add (ball_decay hv g G) ?_
  rw [mul_right_comm _ _ (exp _),←exp_add]
  have bn := budget_pos (n:=n) (K:=0) le_rfl W Y
  have cn : 0 ≤ ∑ j ∈ I,columnCost Y j := sum_nonneg fun _ _ => cc_nn _ _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left g 1) (sq_nonneg (len I v))]


def tileError (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) (θ s x : Vec p)
    (σ M H G A g : ℝ) :=
  localWeight θ x σ * ballBase Y W I θ s M H G A * (√(Real.pi / min g 1))^I.card

end HD44.Six.Counts.SparseRank.Tiles
