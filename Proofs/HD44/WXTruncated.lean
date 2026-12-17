import HD44.WXVerified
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
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}

open GaussianPair

/-- A deterministic comparison. The two multiplier distributions now enter
only through their fourth raw moment. -/
def GaussianFitError (η M κ K b ρ T R H : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    goalRate n p < window η M K T κ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ q, Location n p q T → lowerChart P n M 4 q η →
    ∀ F : Mat p, Factor P F →
    ∀ A C δ : ℝ, uniformPrice η T κ*fittedBase M T κ ≤ A → 1 ≤ A →
    ∀ W : Weights p C, W.w = invoice F q A →
    ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
    ∀ ν, ν = W₁ ∨ ν = W₂ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      |gaussianCorrection Y q t (Wild45.raw ν 4) I κ R H -
        fitJet Y q t (Wild45.raw ν 4) I| ≤ exp (-blockExponent n p I.card T κ)/16

theorem fitted_of_gaussian_error (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M) (kp : 0 < κ)
    (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (det : ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      GaussianFitError η M κ K b ρ (locationCost η K) R H) :
    SpatialFittedBounds η M κ K b ρ := by
  let T := locationCost η K
  have tu : 1 ≤ T := one_location ep K
  apply fitted_of_small ep eu mn kp ku bp ru
  filter_upwards [det] with R bc
  filter_upwards [bc,eventually_ge_atTop 0] with H gh hn
  obtain ⟨τ₁,p₁,gauss⟩ := gh
  obtain ⟨Z,zn,τ₂,p₂,modl⟩ := fitted_model_estimate ep mn kp ku tu hn R b ρ
  refine ⟨1,Z,le_rfl,zn,?_⟩
  filter_upwards [eventually_ge_atTop (uniformPrice η T κ*fittedBase M T κ),eventually_ge_atTop 1]
    with A ba ap
  apply Eventually.of_forall
  intro δ
  refine ⟨min τ₁ τ₂,lt_min p₁ p₂,?_⟩
  intro n p _ _ rate rs P law q loc lo F fac W we Y ok t pa ν hv I ne io _
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have a := modl n p r₂ rs P law q loc lo F fac A _ δ ba ap W we Y ok t pa ν hv I ne io
  have d := gauss n p r₁ rs P law q loc lo F fac A _ δ ba ap W we Y ok t pa ν hv I ne io
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  rw [←gaussian_correction mn kp law rg cl io q t ν R H] at d
  have eq (x y z w : ℝ) : x-z-w = (x-y) + (y-z-w) := by ring
  rw [correctionError,eq _ (symbolMass n I (boundAt (trim Y) q t) R H (modelWave Y q t ν I κ))]
  exact (abs_add_le ..).trans (add_le_add a d)

end HD44.Six.Counts.SparseRank.Tiles
