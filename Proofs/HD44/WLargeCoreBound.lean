import HD44.WCore
import HD44.WShiftWave
import HD44.WThresholdEnvelope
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

theorem core_envelope_price (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (des : Mill.design P M Y) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (u : I → Bool) :
    Integrable (gaussEnvelope Y I κ u) ∧
    (∫ x in Uniform.Cubic.orthant I (boundAt (trim Y) q t), gaussEnvelope Y I κ u x) ≤
      (gaussCost * thresholdPrice η M T κ)^I.card * joint (table F q) I := by
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (show (1:ℝ) ≤ 4 by norm_num)
  have su : ∀ i ∈ I, |selectSigns I u i| = 1 := fun i _ => select_abs I u i
  let f := canonicalTilt Y I (selectSigns I u) κ
  obtain ⟨_,h,g⟩ := gauss_weight law.std cl rg.cap su
    (fun x => ∑ i,f x i * extendI I x i) (fun x => by
      obtain ⟨a,c,_⟩ := canonicalTilt_spec mn kp law rg cl io su x
      exact ⟨f x,a,c,rfl⟩) (boundAt (trim Y) q t)
  have top := threshold_minor mn ep kp ku law fac loc lo rs pa des ne io su
    (y := boundAt (trim Y) q t) (fun i _ => sub_le_self _ (div_nonneg (by norm_num) loc.sp.le))
  refine ⟨h,g.trans ?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left top (pow_nonneg gaussCost_pos.le _)

/-- Integrate an envelope on the spatial ball, then sum over all sign
choices, retaining the Gaussian minor. -/
theorem sum_orthant_price (cn : 0 ≤ C) (z : Vec p)
    (f w : (I → Bool) → (I → ℝ) → ℝ)
    (wn : ∀ u x,0 ≤ w u x)
    (price : ∀ u, Integrable (w u) ∧
      (∫ x in Uniform.Cubic.orthant I z,w u x) ≤ B^I.card * joint (table F q) I)
    (env : ∀ u,∀ x ∈ innerBall n I R, |f u x| ≤ C^I.card * w u x) :
    |∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,f u x| ≤
      (2*(C*B))^I.card * joint (table F q) I := by
  let O := Uniform.Cubic.orthant I z
  let U := innerBall n I R
  have me : MeasurableSet (O ∩ U) := (Uniform.Cubic.orthant_meas ..).inter (ball_meas ..)
  have bound (u : I → Bool) :
      |∫ x in O ∩ U,f u x| ≤ C^I.card * (B^I.card * joint (table F q) I) := by
    obtain ⟨ig,pg⟩ := price u
    rw [← Real.norm_eq_abs]
    have maj : ∀ᵐ x ∂volume.restrict (O ∩ U), ‖f u x‖ ≤ C^I.card * w u x := by
      filter_upwards [ae_restrict_mem me] with x hx
      rw [Real.norm_eq_abs]
      exact env u x hx.2
    refine (norm_integral_le_of_norm_le (ig.const_mul _).integrableOn maj).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set ig.integrableOn
      (Eventually.of_forall (wn u)) (Eventually.of_forall fun _ h => h.1)).trans pg)
      (pow_nonneg cn _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => bound u).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  push_cast
  rw [mul_pow,mul_pow]
  ring

end HD44.Six.Counts.SparseRank.Tiles
