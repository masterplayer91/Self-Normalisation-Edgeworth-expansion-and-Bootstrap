import HD44.WPoint
import HD44.WPrePhase
import HD44.WLower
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


theorem inner_major (ht : On θ I) (th : Through Y I s θ (extendI I x)) (gp : 0 < g)
    (low : ∀ v ∈ innerBall n I H, ‖radialTaylor Y q t s θ ν I v‖ ≤
        exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2 + A*I.card))
    (c₀ : ℝ) :
    ‖innerDensity Y q t s θ (extendI I x) ν I 0 c₀ H‖ ≤
      (exp A * √(Real.pi/g))^I.card * exp (-(∑ i,θ i*extendI I x i)/2) := by
  let c := exp A ^ I.card * exp (-(∑ i,θ i*extendI I x i)/2)
  have cn : 0 ≤ c := by unfold c; positivity
  let U := (Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H
  have me : MeasurableSet U := (outside_meas ..).compl.inter (ball_meas ..)
  have maj : ∀ᵐ v ∂volume.restrict U, ‖tileWave Y q t s θ (extendI I x) ν I 0 v‖ ≤
      c * exp (-g*len I v^2) := by
    filter_upwards [ae_restrict_mem me] with v hv
    rw [tileWave,norm_mul,prefactor_zero_norm]
    refine (mul_le_mul_of_nonneg_left (low v hv.2) (exp_nonneg _)).trans_eq ?_
    unfold c
    rw [energy_at ht th,←exp_nat_mul,←exp_add,←exp_add,←exp_add]
    congr 1
    ring
  obtain ⟨ig,vol⟩ := radial_volume I gp
  have i := ig.const_mul c
  rw [innerDensity,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  refine (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [Real.two_le_pi]))).trans ?_
  refine (norm_integral_le_of_norm_le i.integrableOn maj).trans ?_
  refine (setIntegral_le_integral i (Eventually.of_forall fun v =>
    mul_nonneg cn (exp_pos _).le)).trans ?_
  rw [integral_const_mul,vol,mul_pow]
  unfold c
  exact le_of_eq (by ring)

theorem uniform_inner_envelope (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (bn : 0 ≤ B) (hn : 0 ≤ H) (R b ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), Laws P M κ K b ρ → Mill.design P M Y →
    Regime n p M κ →
    ∀ q t : ℝ, (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ B) →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ c₀ : ℝ, ∀ u : I → Bool, ∀ x ∈ innerBall n I R,
    ‖innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I 0 c₀ H‖ ≤ C^I.card * gaussEnvelope Y I κ u x := by
  have ln : 0 ≤ spatialScale κ R := by unfold spatialScale; positivity
  obtain ⟨A,g,_,gp,τ,tp,f⟩ := uniform_lower mn kp kn ln bn hn
  refine ⟨exp A * √(Real.pi/g),by positivity,τ,tp,?_⟩
  intro n p hn' hp' rate P Y law des rg q t mass ν hv I ne io c₀ u x hx
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨ht,th,ub⟩ := canonicalTilt_spec mn kp law rg cl io (fun i _ => select_abs I u i) x
  exact inner_major ht th gp (f n p rate P Y law.std law.spec des ν hv I ne io _ _ ht
    (ub.trans (ball_room κ hx)) (select_abs I u) q t mass) c₀

end HD44.Six.Counts.SparseRank.Tiles
