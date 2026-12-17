import SelfNormalized.Section838FouRelative
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace Section811
theorem gauss_euclid_integrable {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin k) => Real.exp (-(c * ‖ξ‖ ^ 2))) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin k))
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  refine h.congr (ae_of_all _ fun ξ => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring
theorem gauss_euclid_integral {k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ ξ : EuclideanSpace ℝ (Fin k), Real.exp (-(c * ‖ξ‖ ^ 2)) = (π / c) ^ ((k : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin k)) hc
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]; congr 1; funext ξ; ring_nf


end Section811
namespace EvenFit
open Section811
variable {k:ℕ}
theorem fit_absorb {a x : ℝ} (ap : 0 < a) (xn : 0 ≤ x) :
    (1+x)^6 * exp (-(a*x)) ≤ fitAbsorb a * exp (-(a/2*x)) := by
  have u : 1+x ≤ (1+12/a) * exp (a*x/12) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (by positivity : 0 ≤ 1+12/a))
    field_simp
    apply (le_div_iff₀ (by positivity : 0 < a * 12)).mpr
    nlinarith [mul_nonneg (sq_nonneg a) xn]
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) u 6
  rw [mul_pow, ←Real.exp_nat_mul] at e
  refine (mul_le_mul_of_nonneg_right e (exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ←exp_add]
  unfold fitAbsorb
  congr 2
  norm_num
  ring

def fitFreq (ξ : EuclideanSpace ℝ (Fin k)) : Vec k := fun j => -(2*π*ξ j)

theorem fit_energy (ξ : EuclideanSpace ℝ (Fin k)) :
    energy (fitFreq ξ) = (2*π)^2*‖ξ‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, mul_sum]
  unfold energy fitFreq
  apply sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs, neg_sq, mul_pow]

def fitDelta (a T : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :=
  let E := (2*π)^2 * ‖ξ‖^2
  (1+E)^6 * exp (-(a*min (T^2) E))

def fitGauss (a : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :=
  fitAbsorb a * exp (-(fitRate a*‖ξ‖^2))

theorem fit_pointwise {a v : ℝ} (ap : 0 < a) (vp : 0 < v) (T : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k)) :
    fitDelta a T ξ * exp (-(2*π^2*v*‖ξ‖^2)) ≤
      fitGauss a ξ + exp (-(a*T^2)) * fitGauss (v/2) ξ := by
  let E := (2*π)^2 * ‖ξ‖^2
  have en : 0 ≤ E := by unfold E; positivity
  have nn (b : ℝ) : 0 ≤ fitGauss b ξ := by unfold fitGauss fitAbsorb; positivity
  have sp : 0 ≤ 2*π^2*v*‖ξ‖^2 := by positivity
  have aux (b : ℝ) (bp : 0 < b) : (1+E)^6 * exp (-(b*E)) ≤ fitGauss b ξ := by
    refine (fit_absorb bp en).trans_eq ?_
    unfold E fitGauss fitRate
    rw [mul_assoc (b/2)]
  change (1+E)^6 * exp (-(a*min (T^2) E)) * _ ≤ _
  rcases le_total E (T^2) with h|h
  · rw [min_eq_right h]
    exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr sp))).trans
      ((aux a ap).trans (le_add_of_nonneg_right (mul_nonneg (exp_nonneg _) (nn _))))
  · rw [min_eq_left h, show 2*π^2*v*‖ξ‖^2 = v/2*E by unfold E; ring, mul_comm ((1+E)^6),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (aux (v/2) (by positivity)) (exp_nonneg _)).trans
      (le_add_of_nonneg_left (nn _))

theorem fit_gauss_integral (k : ℕ) {a : ℝ} (ap : 0 < a) :
    Integrable (fitGauss (k:=k) a) ∧
      (∫ ξ : EuclideanSpace ℝ (Fin k), fitGauss a ξ) = fitIntegral k a := by
  have rp : 0 < fitRate a := by unfold fitRate; positivity
  refine ⟨(gauss_euclid_integrable rp).const_mul _,?_⟩
  unfold fitGauss fitIntegral
  rw [integral_const_mul, gauss_euclid_integral rp]

theorem fit_delta_L1 (k : ℕ) {a v : ℝ} (ap : 0 < a) (vp : 0 < v) (T : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
       fitDelta a T ξ * exp (-(2*π^2*v*‖ξ‖^2))) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin k),
       fitDelta a T ξ * exp (-(2*π^2*v*‖ξ‖^2))) ≤ fitCost k a v T := by
  obtain ⟨h₁,e₁⟩ := fit_gauss_integral k ap
  obtain ⟨h₂,e₂⟩ := fit_gauss_integral k (by positivity : 0 < v/2)
  have h₃ := h₂.const_mul (exp (-(a*T^2)))
  have h := h₁.add h₃
  have i : Integrable (fun ξ : EuclideanSpace ℝ (Fin k) =>
      fitDelta a T ξ * exp (-(2*π^2*v*‖ξ‖^2))) := by
    refine h.mono' (Continuous.aestronglyMeasurable (by unfold fitDelta;fun_prop)) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold fitDelta; positivity)]
    exact fit_pointwise ap vp T ξ
  refine ⟨i,(integral_mono i h (fun ξ => fit_pointwise ap vp T ξ)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₃, integral_const_mul, e₁,e₂]
  rfl


end EvenFit
end OrdinaryWildThreeHalves
