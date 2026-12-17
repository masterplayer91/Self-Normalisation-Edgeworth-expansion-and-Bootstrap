import HD44.WLargeCoreBound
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
open Uniform.Cubic (On extendI len signDir selectSigns select_abs prefactor)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ g R c₀ h : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {I : Finset (Fin p)}
variable {W : Weights p B} {s θ z y : Vec p} {u : I → Bool} {x : I → ℝ}


/-- Invert the supplied symbol on the prescribed frequency ball. The
symbol already includes the Fourier prefactor. -/
def symbolMass (n : ℕ) (I : Finset (Fin p)) (z : Vec p) (R H : ℝ)
    (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ) :=
  ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,
    ((∫ v in innerBall n I H, jet u x v) / ((2*Real.pi:ℝ):ℂ)^I.card).re

def symbolCost (η M T κ C g : ℝ) :=
  2*((C*√(Real.pi/g))*(gaussCost*thresholdPrice η M T κ))

theorem symbolCost_nn (η M : ℝ) (kp : 0 < κ) (tu : 1 ≤ T) (cn : 0 ≤ C) (g : ℝ) :
    0 ≤ symbolCost η M T κ C g := by
  have gn := gaussCost_pos
  have th := zero_le_one.trans (thresholdPrice_one η M kp tu)
  unfold symbolCost
  positivity

namespace Symbol

theorem remove_cut (n : ℕ) [NeZero n] (ne : I.Nonempty) (hn : 0 ≤ H) :
    (Uniform.Cubic.outside n I (H+1))ᶜ ∩ innerBall n I H = innerBall n I H := by
  apply Set.inter_eq_self_of_subset_right
  have ip : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dx := size_lb (n:=n) (p:=p)
  have dp := zero_lt_one.trans_le dx
  have h : H < (H+1)*Dsize n p :=
    (lt_add_one H).trans_le (le_mul_of_one_le_right (by positivity) dx)
  intro v hv
  change len I v ≤ _ at hv
  change ¬ _ ≤ len I v
  apply not_le.mpr
  refine lt_of_le_of_lt hv ?_
  have e := mul_lt_mul_of_pos_right h (show 0 < √(I.card:ℝ)*√(Dsize n p) by positivity)
  rw [mul_assoc H]
  apply e.trans_eq
  rw [pow_succ,sq_sqrt dp.le]
  ring

theorem frequency_int (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (hn : 0 ≤ H)
    (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (x : I → ℝ) :
    IntegrableOn (fun v => prefactor I θ (extendI I x) 0 v * coreTaylor Y q t s θ ν I v)
      (innerBall n I H) := by
  have i := tileWave_integrable Y q t s θ x hv 0 (H+1) H
  have j := tileWave_integrable Y q t (-s) θ x hv 0 (H+1) H
  rw [remove_cut n ne hn] at i j
  have e (v : I → ℝ) : prefactor I θ (extendI I x) 0 v * coreTaylor Y q t s θ ν I v =
      (tileWave Y q t s θ (extendI I x) ν I 0 v + tileWave Y q t (-s) θ (extendI I x) ν I 0 v)/2 := by
    rw [←even_radial_cosh hv,evenRadialTaylor,tileWave,tileWave]
    ring
  simp_rw [e]
  exact (i.add j).div_const _

theorem space_int (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (reg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (hn : 0 ≤ H) (q t R : ℝ)
    (z : Vec p) (u : I → Bool) :
    IntegrableOn (fun x => (coreDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I 0 H).re)
      (Uniform.Cubic.orthant I z ∩ innerBall n I R) := by
  have i := evenInnerDensity_re_int mn kp law reg cl io hv q t 0 (H+1) H R z u
  unfold evenInnerDensity at i
  simp_rw [remove_cut n ne hn,even_radial_cosh hv] at i
  exact i

theorem compare_integrals {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f j : Ω → E} {r : Ω → ℝ} (fi : Integrable f μ) (jm : Measurable j)
    (ri : Integrable r μ) (bd : ∀ᵐ x ∂μ,‖f x - j x‖ ≤ r x) :
    ‖(∫ x,f x ∂μ) - ∫ x,j x ∂μ‖ ≤ ∫ x,r x ∂μ := by
  have ij := Integrable.mono' ri (fi.aestronglyMeasurable.sub jm.aestronglyMeasurable) bd
  have ji : Integrable j μ := by simpa only [sub_sub_cancel] using fi.sub ij
  rw [← integral_sub fi ji]
  exact norm_integral_le_of_norm_le ri bd

end Symbol

end HD44.Six.Counts.SparseRank.Tiles
