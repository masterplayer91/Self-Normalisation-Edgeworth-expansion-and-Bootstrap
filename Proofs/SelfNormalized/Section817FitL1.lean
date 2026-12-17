import SelfNormalized.Section817FitRadius

/-! An explicit, integrable relative Fourier error for all frequencies
of the fitted symmetrised tangent law at either contour threshold. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811

def fitAbsorb (a : ℝ) := (1+12/a)^6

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

def fitDecay (c κ : ℝ) := decay c * (κ/8)
theorem fit_decay_pos (cp : 0 < c) (kp : 0 < κ) : 0 < fitDecay c κ :=
  mul_pos (lt_min (by norm_num) (by positivity)) (by positivity)

def fitDelta (a T : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :=
  let E := (2*π)^2 * ‖ξ‖^2
  (1+E)^6 * exp (-(a*min (T^2) E))

theorem fit_delta_eq (c κ T : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :
    (1+energy (fitFreq ξ))^6 * fade c κ T (fitFreq ξ) =
      fitDelta (fitDecay c κ) T ξ := by
  unfold fade fitDelta fitDecay
  rw [fit_energy, neg_mul, ←mul_assoc (decay c)]

def fitRate (a : ℝ) := a/2*(2*π)^2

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

def fitIntegral (k : ℕ) (a : ℝ) := fitAbsorb a * (π/fitRate a)^((k:ℝ)/2)
def fitCost (k : ℕ) (a v T : ℝ) :=
  fitIntegral k a + exp (-(a*T^2)) * fitIntegral k (v/2)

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


def fitResidual (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (R : Table k) (t : ℝ) (θ : Vec k) (v : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k)) :=
  let a := contour θ (fitFreq ξ)
  ‖tangentCF ν a t J x - response a t R J x‖ * exp (-(2*π^2*v*‖ξ‖^2))

theorem fitResidual_measurable (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (R : Table k) (t : ℝ) (θ : Vec k) (v : ℝ) :
    Measurable (fitResidual ν J x R t θ v) := by
  let a := fun ξ : EuclideanSpace ℝ (Fin k) => contour θ (fitFreq ξ)
  have h (s : ℝ) : Measurable (fun ξ =>
      ∫ w, Complex.exp (correction (a ξ) t + signedTangent (a ξ) t J x w s) ∂sample ν n) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    unfold correction signedTangent a contour fitFreq waveArgument resample coordinateEmpiricalSquare
    fun_prop
  have m : Measurable (fun ξ => tangentCF ν (a ξ) t J x) := by
    exact ((h 1).add (h (-1))).div_const _
  have r : Measurable (fun ξ => response (a ξ) t R J x) := by
    apply Continuous.measurable
    unfold response gaussian quad correction a contour fitFreq waveArgument
    fun_prop
  exact ((m.sub r).norm).mul (by fun_prop)

/-- All frequencies at either real point and either threshold, without
a sample-dependent real tilt prefactor. -/
theorem fit_explicit_L1 [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H v : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T) (vp : 0 < v)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16) :
    Integrable (fitResidual ν J x (pop J P) t θ v) ∧
    (∫ ξ, fitResidual ν J x (pop J P) t θ v ξ) ≤
      exp (bil (pop J P) θ θ/2) * (2 * exp 1 * width (fitV k B H) (pop J P) J x *
        fitCost k (fitDecay c κ) v T) := by
  let a := fitDecay c κ
  let b := exp (bil (pop J P) θ θ/2) * (2 * exp 1 * width (fitV k B H) (pop J P) J x)
  let f (ξ : EuclideanSpace ℝ (Fin k)) := fitDelta a T ξ * exp (-(2*π^2*v*‖ξ‖^2))
  have bpos : 0 ≤ b := by
    have := width_nn (pop J P) J x (fitV k B H)
    unfold b; positivity
  obtain ⟨i,h⟩ := fit_delta_L1 k (fit_decay_pos cp kp) vp T
  have hb : Integrable (fun ξ => b*f ξ) := i.const_mul b
  have bb (ξ : EuclideanSpace ℝ (Fin k)) : fitResidual ν J x (pop J P) t θ v ξ ≤ b*f ξ := by
    have e := fit_relative data wgt bn kp cp gap J x θ (fitFreq ξ) t g tp th ts hH eh sh sm
    rw [fit_delta_eq] at e
    exact (mul_le_mul_of_nonneg_right e (exp_nonneg _)).trans_eq (by unfold b f a;ring)
  have intg : Integrable (fitResidual ν J x (pop J P) t θ v) := by
    refine hb.mono' (fitResidual_measurable ..).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold fitResidual;positivity)]
    exact bb ξ
  refine ⟨intg,(integral_mono intg hb bb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h bpos).trans_eq (by unfold b; ring)

end OrdinaryWildThreeHalves.EvenFit
end
