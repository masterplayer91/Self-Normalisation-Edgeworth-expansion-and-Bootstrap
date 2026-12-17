import HD44.WBaseFreqTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}


open TrialPoly (innerBall ball_meas radial_volume)
open Uniform.Cubic (len len_sq)
variable {R T H G : ℝ}


theorem base_freq_eventually (κ R T : ℝ) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ 2*(κ⁻¹ + (ballLoss R T κ + 2) + 4) ≤ H :=
  (eventually_ge_atTop _).and (eventually_ge_atTop _)

/-- Removing the Gaussian frequency cutoff costs one sixteenth of the
exponential block tolerance, uniformly over every spatial threshold. -/
theorem base_freq_tail (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ne : I.Nonempty) (hp : 1 ≤ H) (hg : 2*(κ⁻¹ + (ballLoss R T κ + 2) + 4) ≤ H)
    (z : Vec p) :
    |(∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        baseDensity Y I κ u x) -
      (∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        truncBase Y I κ H u x)| ≤ exp (-blockExponent n p I.card T κ)/16 := by
  let E := Uniform.Cubic.orthant I z ∩ innerBall n I R
  let G := ballLoss R T κ
  let d := (I.card:ℝ)*Dsize n p
  have dx : 1 ≤ d := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ne.card_pos : (1:ℝ) ≤ I.card) size_lb
  have half : exp (-(G+2)*d) ≤ exp (-G*d)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have u : 2 ≤ exp (2*d) := by linarith only [dx,Real.add_one_le_exp (2*d)]
    refine (mul_le_mul_of_nonneg_left u (exp_nonneg _)).trans_eq ?_
    rw [←exp_add];congr 1;ring
  have fe : volume E < ⊤ := lt_of_le_of_lt
    (measure_mono Set.inter_subset_right) (innerBall_volume n I R).1
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ _u : I → Bool,(∫ _x in E,exp (-G*d))/2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
      refine (BaseFreq.integrated_gap mn kp law r cl io ne hp hg u fe).trans ?_
      rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left half measureReal_nonneg
    _ ≤ _ := by
      rw [←sum_div]
      have l : (∑ _u : I → Bool,∫ _x in E,exp (-G*d)) ≤ exp (-blockExponent n p I.card T κ)/8 :=
        ball_loss ne le_rfl z
      linarith only [l]

theorem base_freq_uniform (κ R T : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}
      {Y : Rows n p} {P : RowLaw p} {M K b ρ : ℝ},
      0 ≤ M → 0 < κ → Laws P M κ K b ρ → Regime n p M κ →
      closeGram P M 4 (trim Y) → I.card ≤ order n p → I.Nonempty → ∀ z : Vec p,
    |(∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        baseDensity Y I κ u x) -
      (∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
        truncBase Y I κ H u x)| ≤ exp (-blockExponent n p I.card T κ)/16 := by
  filter_upwards [base_freq_eventually κ R T] with H h
  intro n p _ _ I Y P M K b ρ mn kp law r cl io ne z
  exact base_freq_tail mn kp law r cl io ne h.1 h.2 z

end HD44.Six.Counts.SparseRank.Tiles
