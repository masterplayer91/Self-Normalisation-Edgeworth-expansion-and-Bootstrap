import HD44.WLargeCoreBound
import HD44.WCoeff
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y D : Rows n p}
variable {a h q t : ℝ} {s : Vec p}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet (Controlled)
open TrialPoly (levelFloor level_pos location_lower)
variable {P : RowLaw p} {F : Mat p} {η T M κ K b ρ : ℝ}
open TrialPoly
open Wild45 (W₁ W₂)
open Uniform.Cubic (selectSigns select_abs extendI)
variable {C B R H c₀ : ℝ} {ν : ProbabilityMeasure ℝ}

/-- Uniform control of the unshifted core on every selected nonempty minor.
The constants are chosen before the invoice and the data. -/
theorem uniform_core_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (hn : 0 ≤ H) (R b ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
    ∀ (P : RowLaw p) (Y : Rows n p), Laws P M κ K b ρ → Mill.design P M Y →
    ∀ q t, Location n p q T → lowerChart P n M 4 q η →
    ∀ F : Mat p, Factor P F → padded η t →
      (∀ j,∑ i,|coefficients n (chart Y q t) j i| ≤ trialR η M K T κ) →
    ∀ ν, ν = W₁ ∨ ν = W₂ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      |evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)| ≤
        C^I.card * joint (table F q) I := by
  have bn : 0 ≤ trialR η M K T κ := zero_le_one.trans (le_max_left ..)
  obtain ⟨C,cn,τ,tp,bd⟩ := uniform_inner_envelope mn kp ku.le bn hn R b ρ
  have cp : 0 < H+1 := by positivity
  have gp := gaussCost_pos
  have th := zero_le_one.trans (thresholdPrice_one η M kp tu)
  refine ⟨2*(C*(gaussCost*thresholdPrice η M T κ)),by positivity,
    min τ (exp (H/(H+1)+1)^2)⁻¹,lt_min tp (by positivity),?_⟩
  intro n p hn' hp' rate rs P Y law des q t loc lo F fac pa mass ν hv I ne io
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have env := bd n p r₁ P Y law des rg q t mass ν hv I ne io (H+1)
  rw [← sum_core_mass mn kp law rg cl io hv ne cp r₂]
  exact sum_orthant_price (n:=n) (R:=R) cn (boundAt (trim Y) q t)
    (refWave Y q t ν I κ 0 (H+1) H) (gaussEnvelope Y I κ) (fun _ _ => exp_nonneg _)
    (core_envelope_price mn ep kp ku law fac loc lo rs pa des ne io)
    (fun u x hx => (Complex.abs_re_le_norm _).trans (env u x hx))

theorem uniform_large_core (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (hn : 0 ≤ H) (R b ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ q, Location n p q T → lowerChart P n M 4 q η →
    ∀ F : Mat p, Factor P F →
    ∀ A C₀ δ : ℝ, uniformPrice η T κ*fittedBase M T κ ≤ A → 1 ≤ A →
    ∀ W : Weights p C₀, W.w = invoice F q A →
    ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
    ∀ ν, ν = W₁ ∨ ν = W₂ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      |evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)| ≤
        C^I.card * joint (table F q) I := by
  obtain ⟨B,bn,τ,tp,bd⟩ := uniform_core_bound mn ep kp ku tu hn R b ρ
  refine ⟨B,bn,τ,tp,?_⟩
  intro n p hn' hp' rate rs P law q loc lo F fac A C δ ba ap W we Y ok t pa
  exact bd n p rate rs P Y law ok.1 q t loc lo F fac pa
    (trial_coeff mn ep kp ku law fac loc lo rs ok pa ba ap we)

end HD44.Six.Counts.SparseRank.Tiles
