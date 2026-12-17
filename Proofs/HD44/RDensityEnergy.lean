import HD44.RDensityMajor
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

/-- The covariance equation for a tilt through a specified spatial point. -/
def Through (Y : Rows n p) (I : Finset (Fin p)) (s θ x : Vec p) :=
  ∀ i ∈ I,(∑ j,(s i * gram (trim Y) i j / (n:ℝ) * s j) * θ j) = x i

theorem energy_at (hon : On θ I) (through : Through Y I s θ x) :
    MarkLF.quadratic Y (signDir s θ) = ∑ i, θ i * x i := by
  unfold MarkLF.quadratic
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · rw [←through i hi,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [signDir]; ring
  simp [signDir,hon i hi]

theorem nonneg_at (hon : On θ I) (through : Through Y I s θ x) :
    0 ≤ ∑ i, θ i * x i := by
  rw [←energy_at hon through,← MarkLF.freq_quad]
  positivity

theorem weight_exact (hon : On θ I) (through : Through Y I s θ x) (σ : ℝ) :
    localWeight θ x σ * exp (MarkLF.quadratic Y (signDir s θ)/2) =
    exp (σ^2/2 * ∑ i, θ i^2) * exp (-(∑ i,θ i*x i)/2) := by
  rw [localWeight,energy_at hon through,←exp_add,←exp_add]
  ring_nf

theorem weight_bound (hon : On θ I) (through : Through Y I s θ x)
    (sm : σ^2/2 * ∑ i, θ i^2 ≤ A*I.card) :
    localWeight θ x σ * exp (MarkLF.quadratic Y (signDir s θ)/2) ≤
    exp A ^ I.card * exp (-(∑ i,θ i*x i)/2) := by
  rw [weight_exact hon through,← Real.exp_nat_mul,mul_comm (I.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr sm) (exp_pos _).le

end HD44.Six.Counts.SparseRank.Tiles
