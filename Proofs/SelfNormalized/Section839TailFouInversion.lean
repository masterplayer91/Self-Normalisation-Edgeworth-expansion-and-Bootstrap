import SelfNormalized.Section839TailFouOrthant
import SelfNormalized.Section839RelativeSpectrum
import SelfNormalized.Section839TailFouCompensate
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

open WildOrthantGeometry (gaussianOrthantMass)
open OrdinaryWildThreeHalves.Calibration.Endpoints.Response (fit_dual)

/-- Inversion at the population precision for a Gram and cubic refit.
No frequency hypotheses are left. All design conditions are explicit. -/
theorem conditional_orthant [NeZero n] (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : Gap3 ν c) (A : Fin k → Vec p)
    (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    {T H h : ℝ}
    (g : Geometry (centeredDesign J x) univ B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h) (hH : 1 ≤ H) (sh : |t| ≤ H) (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) :
    |smoothed P F J x t r α ν v q - model P F J x t r α ν A v q| ≤
      fitPrice k v H (allowance P F J x r α B (fitV k B H)) (exp (-2)*c) κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let R' := R⁻¹
  let D := fitDual P J A
  let W := allowance P F J x r α B (fitV k B H)
  let C := fitAmp k v H W
  let a := fitDecay (exp (-2)*c) κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos (by positivity:0<exp (-2)*c) kp
  have wn : 0 ≤ W := allowance_nn ..
  have cn : 0 ≤ C := by unfold C fitAmp; positivity
  have en : 0 ≤ C * fitCost k a v T := by
    unfold fitCost fitIntegral fitRate fitAbsorb a
    positivity
  have symmR (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp := population_block_inverse_spectrum P data kp up J
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R R' fac sp.2.1
  have rep := density_rep P F J x t r α ν D
  have ac : Continuous (fitFactor A) := by unfold fitFactor;fun_prop
  have tc := continuous_trial P F J x t r α
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : WildOrthantGeometry.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have delta := fit_delta_L1 k ap vp T
  unfold smoothed model fitPrice
  refine smoothed_orthant_comparison (sample ν n) (fitStd p)
    (fun _ => 1) measurable_const (integrable_const _) (refitTrial P F J x t r α) tc.measurable
    _ rep.meas rep.base (fitFactor A) ac.measurable hv R R' symmR sp.2.2.1 sp.2.1
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le) up.le kp
    (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2)
    (fun z => (population_block_spectrum P data J z).2)
    (fun z => (population_block_spectrum P data J z).1)
    q h _ ht en Q qeq (fun θ _ => mult_int wgt (by fun_prop))
    (fun θ _ => rep.factor_intg A θ) (fun _ ξ => C*fitDelta a T ξ) ?_ ?_ ?_
  · intro θ he ξ
    exact tilted_estimate P F J x t r α data wgt bn match3 kp cp gap g tp ts θ
      (he.trans eT) hH (he.trans eH) sh sm rs (v:=v) D A fac dual ξ
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn


#print axioms conditional_orthant
end OrdinaryWildThreeHalves.EvenFit.One.Refit
