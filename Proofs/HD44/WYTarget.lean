import HD44.WYFull
import HD44.WYTail
import HD44.VTarget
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

/-- Uniform removal of both cutoffs for the retained Gaussian correction. -/
theorem full_truncation (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (T b ρ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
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
        fullCorrection Y q t (Wild45.raw ν 4) I κ| ≤ exp (-blockExponent n p I.card T κ)/16 := by
  let B := trialR η M K T κ
  obtain ⟨τ,pτ,size⟩ := MarkLF.low_cut 1 1
  filter_upwards [symbol_truncation (waveDecay (polyPrice M κ B) K κ) T κ] with R rr
  filter_upwards [rr] with H bound
  refine ⟨min τ (Mill.limit η M K),lt_min pτ (Mill.limit_pos _ _ _ mn),?_⟩
  intro n p _ _ rate rs P law q loc lo F fac A C δ ba ap W we Y ok t pa ν hv I ne io
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have sz := (size n p r₁ I ne io).2.1
  exact bound ne (boundAt (trim Y) q t) (correctionWave Y q t (Wild45.raw ν 4) I κ)
    (correction_cont Y q t (Wild45.raw ν 4) I κ) (full_decay ep mn kp ku law fac loc lo rs r₂ ok pa ba ap we hv ne io sz)

/-- Conditional on the exact deterministic identity for the Gaussian operator. -/
theorem fitted_of_jet_identity (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (eq : GaussianJetIdentity η M κ K b ρ) :
    SpatialFittedBounds η M κ K b ρ := by
  apply fitted_of_gaussian_error ep eu mn kp ku bp ru
  filter_upwards [full_truncation ep mn kp ku (locationCost η K) b ρ] with R cr
  filter_upwards [cr] with H bound
  obtain ⟨τ,tp,h⟩ := bound
  refine ⟨τ,tp,?_⟩
  intro n p _ _ rate rs P law q loc lo F fac A C δ ba ap W we Y ok t pa ν hv I ne io
  have cen := Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa
  rw [Tilt.fitted_derivatives cen _ io,←eq n p rs P law q loc lo Y ok.1 t pa ν hv I ne io]
  exact h n p rate rs P law q loc lo F fac A C δ ba ap W we Y ok t pa ν hv I ne io

theorem target_of_jet_and_observed (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (eq : GaussianJetIdentity η M κ K b ρ) (obs : ObservedLowBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_low_bounds ep eu mn kp ku bp ru (fitted_of_jet_identity ep eu mn kp ku bp ru eq) obs

end HD44.Six.Counts.SparseRank.Tiles
