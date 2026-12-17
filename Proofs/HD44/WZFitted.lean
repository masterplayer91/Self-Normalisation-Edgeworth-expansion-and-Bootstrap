import HD44.WZProbeLimits
import HD44.WZTarget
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

theorem gaussian_jet (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (b ρ : ℝ) : GaussianJetIdentity η M κ K b ρ :=
  jet_identity_of_probes ep mn kp ku (gaussian_probes mn kp η K b ρ)

/-- The original fitted Gaussian comparison at every padded level. -/
theorem fitted_low (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (b ρ : ℝ) :
    let T := locationCost η K
    ∀ᶠ R : ℝ in atTop, ∀ᶠ _H : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᶠ A : ℝ in atTop, ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ q, Location n p q T → lowerChart P n M 4 q η →
      ∀ F : Mat p, Factor P F →
      ∀ C δ : ℝ, ∀ W : Weights p C, W.w = invoice F q A →
      ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
      ∀ ν, ν = W₁ ∨ ν = W₂ → ∀ sign : ℝ, |sign| ≤ 1 →
      SpatialLow Y (labels p) (coefficients n (chart Y q t))
        (center Y W q t (trialS η M K T κ) M sign) ν F q A T κ
        (HD44.budget n 0 W Y) (columnCost Y) (fun I => diagonal n (trim Y) q t I + fitJet Y q t (Wild45.raw ν 4) I)
        j₀ (spatialScale κ R) (frequencyBill R T κ) c₀ := by
  let T := locationCost η K
  have tu : 1 ≤ T := one_location ep K
  filter_upwards [fitted_full_low ep mn kp ku tu b ρ] with R hr
  filter_upwards [hr] with H hh
  obtain ⟨c,cp,low⟩ := hh
  refine ⟨c,cp,?_⟩
  filter_upwards [low] with A ha
  intro j jp
  obtain ⟨τ,tp,h⟩ := ha j jp
  refine ⟨τ,tp,?_⟩
  intro n p _ _ rate rs P law q loc lo F fac C δ W we Y ok t pa ν hv s hs I ne io
  have cen := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  have eq := gaussian_jet ep mn kp ku b ρ n p rs P law q loc lo Y ok.1 t pa ν hv I ne io
  dsimp only
  rw [Tilt.fitted_derivatives cen _ io,←eq]
  exact h n p rate rs P law q loc lo F fac C δ W we Y ok t pa ν hv s hs I ne io

/-- The fitted input of target_of_low_bounds, with no analytic hypotheses. -/
theorem fitted_low_frequency (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    SpatialFittedBounds η M κ K b ρ :=
  fitted_of_jet_identity ep eu mn kp ku bp ru (gaussian_jet ep mn kp ku b ρ)

/-- The full growing-dimension bound still needs the observed comparison. -/
theorem target_of_observed_low (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (obs : ObservedLowBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_low_bounds ep eu mn kp ku bp ru (fitted_low_frequency ep eu mn kp ku bp ru) obs

end HD44.Six.Counts.SparseRank.Tiles
