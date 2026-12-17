import SelfNormalized.Section818LargeDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

theorem large_positive {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (kp : 0 < κ) (up : 0 < U) (cp : 0 < c)
    (gap : ScalarGap ν c) (J : Fin k ↪ Fin p)
    (x : Rows n p) (t : ℝ) {I : Finset (Fin n)} {T H h : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) {v : ℝ≥0} (hv : v ≠ 0)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h)  (ts : |t| ≤ T/2)
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*H^2)
    (eT : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ (T/2)^2)
    {α : ℝ} (a1:1≤α) (cap : RealCap ν P J x t H α) :
    |fitOrthant ν J x t v q| ≤
      fitPrice k v H (α^k) c κ T U *
        gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q := by
  let R := blockPopulation P J
  let F := R⁻¹
  let W := α^k
  let C := fitAmp k v H W
  let a := fitDecay c κ
  have vp : 0 < (v:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have ap := fit_decay_pos cp kp
  have wn : 0 ≤ W := pow_nonneg (zero_le_one.trans a1) k
  have cn : 0 ≤ C := by unfold C fitAmp; positivity
  have en : 0 ≤ C * fitCost k a v T := by
    unfold fitCost fitIntegral fitRate fitAbsorb a
    positivity
  have rs (i j) : R i j = R j i := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (y (J i)) (y (J j))
  have sp := population_block_inverse_spectrum P data kp up J
  have tc := fit_trial_cont J x t
  let Q := fun θ => bil (pop J P) θ θ - (v:ℝ) * energy θ
  have qeq (θ : Vec k) : SelfNormalized.GaussianOrthant.bil R θ θ =
      Q θ + (v:ℝ) * ∑ j, θ j^2 := (sub_add_cancel _ _).symm
  have delta := fit_delta_L1 k ap vp T
  unfold fitOrthant fitPrice
  have nz : (∫ y in orthant q, smDens (fitPair ν n) (fun _=>0) (fitTrial J x t) v y)=0:=by
    simp [smDens]
  rw [←sub_zero (∫ y in orthant q, smDens (fitPair ν n) (fun _=>1/2) (fitTrial J x t) v y),←nz]
  refine smoothed_orthant_comparison (fitPair ν n) (fitPair ν n)
    (fun _ => 1/2) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable
    (fun _=>0) measurable_const (integrable_const _) (fitTrial J x t) tc.measurable hv R F rs sp.2.2.1 sp.2.1
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le) up.le kp
    (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2)
    (fun z => (population_block_spectrum P data J z).2)
    (fun z => (population_block_spectrum P data J z).1)
    q h _ ht en Q qeq (fun θ _ => fit_pair_integrable wgt (by fun_prop))
    (fun θ _ => by simp) (fun _ ξ => C*fitDelta a T ξ) ?_ ?_ ?_
  · intro θ he ξ
    simp_rw [fit_contour θ ξ]
    simp only [Complex.ofReal_zero,zero_mul,integral_zero,sub_zero]
    rw [fit_pair_transform wgt]
    let y:=fitFreq ξ
    have ee: exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) ≤ fade c κ T y := by
      unfold fade decay
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
        (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))))
    have d:=fit_direct wgt cp gap J x θ y t g tp (he.trans eT) ts
    have r:=d.trans (mul_le_mul (cap θ (he.trans eH)) ee (exp_nonneg _)
      (mul_nonneg (exp_nonneg _) wn))
    have g₁: 1≤2*exp 1:=by linarith [one_le_exp (by norm_num:(0:ℝ)≤1)]
    have g₂: 1≤(1+energy y)^6:=one_le_pow₀ (le_add_of_nonneg_right (e_non _))
    have bd: α^k*fade c κ T y ≤ 2*exp 1*W*fitDelta (fitDecay c κ) T ξ:=by
      rw [← fit_delta_eq]
      exact mul_le_mul (le_mul_of_one_le_left wn g₁)
        (le_mul_of_one_le_left (exp_nonneg _) g₂) (exp_nonneg _) (mul_nonneg (zero_le_one.trans g₁) wn)
    refine r.trans ?_
    rw [mul_assoc (exp _)]
    refine (mul_le_mul_of_nonneg_left bd (exp_nonneg _)).trans ?_
    unfold C fitAmp Q a
    rw [mul_assoc (exp (_ * _ / 2))]
    exact fit_compensate v.2 (he.trans eH) (by unfold fitDelta;positivity)
  · intro θ _
    simp only [mul_assoc C]
    exact delta.1.const_mul C
  · intro θ _
    simp only [mul_assoc C]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left delta.2 cn



end OrdinaryWildThreeHalves.EvenFit
end
