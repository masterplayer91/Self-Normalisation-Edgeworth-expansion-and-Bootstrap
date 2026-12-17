import SelfNormalized.Section817FitHermite
import SelfNormalized.Section817FitMixture
import SelfNormalized.Section811Orthant

/-! From the fitted conditional transforms to a genuine relative orthant
bound. The Gaussian factor is the original population intersection. The
smoothing contribution is priced in the tilt, without changing the precision. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

def fitDual (P : ProbabilityMeasure (Vec p)) (J : Fin k → Fin p) (A : Fin k → Vec p) :
    Fin k → Vec p := fun j i => ∑ m, (blockPopulation P J)⁻¹ j m * A m i

def fitAmp (k : ℕ) (v H w : ℝ) :=
  exp (v*(k*H^2)/2) * (2 * exp 1 * w)

def fitPrice (k : ℕ) (v H w c κ T U : ℝ) :=
  fitAmp k v H w * fitCost k (fitDecay c κ) v T *
    (2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2))) ^ k

def fitOrthant (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (v : ℝ≥0) (q : Vec k) :=
  ∫ y in orthant q, smDens (fitPair ν n) (fun _ => 1/2) (fitTrial J x t) v y

def signedOrthant (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (v : ℝ≥0) (q : Vec k) :=
  ∫ y in orthant q, smDens (fitStd p)
    (fitSigned (fitDual P J A) (raw J x - pop J P) t) (fitFactor A) v y

theorem fit_contour (θ : Vec k) (ξ : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    ((θ j : ℂ) - 2 * π * ξ j * Complex.I) = contour θ (fitFreq ξ) j := by
  unfold contour fitFreq waveArgument
  push_cast;ring

theorem fit_compensate {q e K b v : ℝ} (vb : 0 ≤ v) (hc : e ≤ K) (bn : 0 ≤ b) :
    exp (q/2)*b ≤ exp ((q-v*e)/2)*(exp (v*K/2)*b) := by
  rw [←mul_assoc, ←exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hc vb])) bn

theorem fit_orthant [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : ScalarGap ν c) (J : Fin k ↪ Fin p) (A : Fin k → Vec p)
    (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T H h : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h) (hH : 1 ≤ H) (sh : |t| ≤ H) (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16) :
    |fitOrthant ν J x t v q - signedOrthant P A J x t v q| ≤
      fitPrice k v H (width (fitV k B H) (pop J P) J x) c κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let F := R⁻¹
  let D := fitDual P J A
  let W := width (fitV k B H) (pop J P) J x
  let C := fitAmp k v H W
  let a := fitDecay c κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos cp kp
  have wn : 0 ≤ W := width_nn ..
  have cn : 0 ≤ C := by unfold C fitAmp; positivity
  have en : 0 ≤ C * fitCost k a v T := by
    unfold fitCost fitIntegral fitRate fitAbsorb a
    positivity
  have rs (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp := population_block_inverse_spectrum P data kp up J
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R F fac sp.2.1
  have rep := fit_signed D (raw J x - pop J P) t
  have ac : Continuous (fitFactor A) := by unfold fitFactor;fun_prop
  have tc := fit_trial_cont J x t
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : SelfNormalized.GaussianOrthant.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have delta := fit_delta_L1 k ap vp T
  unfold fitOrthant signedOrthant fitPrice
  refine smoothed_orthant_comparison (fitPair ν n) (fitStd p)
    (fun _ => 1/2) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable
    _ rep.meas rep.base (fitFactor A) ac.measurable hv R F rs sp.2.2.1 sp.2.1
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le) up.le kp
    (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2)
    (fun z => (population_block_spectrum P data J z).2)
    (fun z => (population_block_spectrum P data J z).1)
    q h _ ht en Q qeq (fun θ _ => fit_pair_integrable wgt (by fun_prop))
    (fun θ _ => rep.factor_intg A θ) (fun _ ξ => C*fitDelta a T ξ) ?_ ?_ ?_
  · intro θ he ξ
    simp_rw [fit_contour θ ξ]
    rw [fit_pair_transform wgt, fit_signed_response D A _ (pop_diag data J) fac dual]
    have r := fit_relative data wgt bn kp cp gap J x θ (fitFreq ξ) t g tp
      (he.trans eT) ts hH (he.trans eH) sh sm
    rw [fit_delta_eq] at r
    refine r.trans ?_
    unfold C fitAmp Q W a
    rw [mul_assoc (exp (_ * _ / 2))]
    exact fit_compensate v.2 (he.trans eH) (by
      have := width_nn (pop J P) J x (fitV k B H)
      unfold fitDelta; positivity)
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn

end OrdinaryWildThreeHalves.EvenFit
end
