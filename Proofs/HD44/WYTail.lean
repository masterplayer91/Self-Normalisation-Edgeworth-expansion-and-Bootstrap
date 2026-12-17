import HD44.WYTailSingle
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

/-- The full inverse symbol differs from the joint truncation by at most
one sixteenth of the block allowance. Both cutoffs are uniform in the
dimension, the block and the threshold vector. -/
theorem symbol_truncation (A T κ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
    ∀ {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}, I.Nonempty →
    ∀ (z : Vec p) (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ),
    (∀ u, Continuous (Function.uncurry (jet u))) →
    (∀ u x v, ‖jet u x v‖ ≤ exp (A*((I.card:ℝ)*Dsize n p) -
       √(I.card:ℝ)*√(Dsize n p)*len I x - √(I.card:ℝ)*√(Dsize n p)*len I v)) →
    |symbolMass n I z R H jet - fullMass I z jet| ≤ exp (-blockExponent n p I.card T κ)/16 := by
  let G := ballLoss 0 T κ
  filter_upwards [eventually_ge_atTop (2*(A+8+(G+4)))] with R r
  filter_upwards [eventually_ge_atTop (2*(A+8+(G+4)))] with H h
  intro n p hn hp I ne z jet cf bd
  let d := (I.card:ℝ)*Dsize n p
  have dx : 1 ≤ d := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ne.card_pos : (1:ℝ) ≤ I.card) size_lb
  have half : 2 * exp (-(G+4)*d) ≤ exp (-G*d)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have fee : 4 ≤ exp (4*d) := by linarith only [dx,add_one_le_exp (4*d)]
    refine le_trans (by ring_nf; exact le_rfl :
      2 * exp (-(G+4)*d) * 2 ≤ 4 * exp (-(G+4)*d)) ?_
    refine (mul_le_mul_of_nonneg_right fee (exp_nonneg _)).trans_eq ?_
    rw [←exp_add]
    congr 1
    ring
  unfold symbolMass fullMass
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => exp (-G*d)/2) ?_).trans ?_)
  · intro u _
    exact (Inversion.truncation_single (cf u) (n:=n) (A:=A) (bd u)
      (Uniform.Cubic.orthant I z) r h).trans half
  rw [←sum_div]
  have u : (∑ _u : I → Bool,exp (-G*d)) ≤ exp (-blockExponent n p I.card T κ)/8 :=
    signs_loss ne le_rfl
  linarith only [u]
end HD44.Six.Counts.SparseRank.Tiles
