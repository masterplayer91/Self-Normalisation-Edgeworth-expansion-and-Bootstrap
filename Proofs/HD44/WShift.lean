import HD44.WShiftWave
import HD44.WShiftCut
import HD44.WShell
import HD44.WInner
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Wild45 (W₁ W₂)
open TrialPoly
open Uniform.Cubic (On extendI len signDir selectSigns select_abs outside outside_meas orthant orthant_meas)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


/-- Integrated displacement of the unsmoothed low-frequency reference.
The constant depends only on the fixed coefficient and ball bounds and the
regularity parameters. Both orthants are cut by the same spatial ball. -/
theorem uniform_ref_shift (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (bn : 0 ≤ B) (hn : 0 ≤ H) (R : ℝ) (b ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), Laws P M κ K b ρ → Mill.design P M Y →
    ∀ F : Mat p, Factor P F →
    ∀ q t, Location n p q T → lowerChart P n M 4 q η →
      goalRate n p < window η M K T κ → padded η t →
      (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ B) →
    ∀ ν, ν = W₁ ∨ ν = W₂ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ c₀ : ℝ, ∀ u : I → Bool, ∀ h : ℝ, 0 ≤ h → q*h ≤ 2 →
    ∀ z : Vec p, (∀ i ∈ I, |z i - boundAt (trim Y) q t i| ≤ h) →
      |(∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,refWave Y q t ν I κ 0 c₀ H u x) -
        ∫ x in Uniform.Cubic.orthant I (boundAt (trim Y) q t) ∩ innerBall n I R,
          refWave Y q t ν I κ 0 c₀ H u x| ≤ C^I.card*(q*h)*joint (table F q) I := by
  obtain ⟨C,cn,τ,tp,bd⟩ := uniform_inner_envelope mn kp ku.le bn hn R b ρ
  have sp := zero_le_one.trans (shellPrice_one η M kp tu)
  have gn := gaussCost_pos.le
  refine ⟨C*(gaussCost*shellPrice η M T κ),by positivity,τ,tp,?_⟩
  intro n p hn' hp' rate P Y law reg F fac q t loc lo rs pa mass ν hv I ne io c₀ u h hp hq z hz
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small reg mn (by norm_num : (1:ℝ) ≤ 4)
  have env := bd n p rate P Y law reg rg q t mass ν hv I ne io c₀ u
  obtain ⟨gi,strip⟩ := strip_law mn kp law rg cl io u (boundAt (trim Y) q t) h
  have sh := shell_minor mn ep kp ku law fac loc lo rs pa reg ne io
    (fun i _ => select_abs I u i) hp hq
  have fi : IntegrableOn (refWave Y q t ν I κ 0 c₀ H u) (innerBall n I R) :=
    (innerDensity_integrable Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ).continuous hv 0 c₀ H R).re
  have step := compare_shift fi gi (ball_meas ..) (fun _ => exp_nonneg _) hp hz
    (pow_nonneg cn I.card) (fun x hx => (Complex.abs_re_le_norm _).trans (env x hx))
  refine step.trans ((mul_le_mul_of_nonneg_left (strip.trans
    (mul_le_mul_of_nonneg_left sh (pow_nonneg gn _))) (pow_nonneg cn _)).trans_eq ?_)
  rw [mul_pow,mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Tiles
