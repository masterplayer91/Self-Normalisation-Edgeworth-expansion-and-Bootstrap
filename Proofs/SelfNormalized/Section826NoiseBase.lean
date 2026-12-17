import CompactNoiseLaw
import PositiveFourierDensity
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.EmpiricalOrdinary SelfNormalized.OrdinaryCLT
set_option maxHeartbeats 1200000
variable {p n : ℕ}

/-- Probability density built from the squared Fourier transform of a bump. -/
def noiseBase (p : ℕ) (x : EV p) : ℂ := (normalizedNoise p x : ℂ)

theorem noiseBase_real_cont (p : ℕ) : Continuous (normalizedNoise p) :=
  ((kernelTransform p).continuous.norm.pow 2).div_const _

theorem noiseBase_cont (p : ℕ) : Continuous (noiseBase p) :=
  Complex.continuous_ofReal.comp (noiseBase_real_cont p)

theorem noiseBase_int (p : ℕ) : Integrable (normalizedNoise p) := by
  have iw : Integrable (noiseWeight p) := by simpa using weight_moment p 0
  exact iw.div_const _

theorem noiseBase_mass (p : ℕ) : (∫ x, normalizedNoise p x) = 1 := by
  rw [show normalizedNoise p = fun x => noiseWeight p x / (∫ z, noiseWeight p z) by rfl,
    integral_div, div_self (weight_pos p).ne']

theorem noiseBase_first (p : ℕ) : Integrable (fun x => ‖x‖ * normalizedNoise p x) := by
  simp only [normalizedNoise, ← mul_div_assoc]
  exact (show Integrable (fun x => ‖x‖ * noiseWeight p x) by simpa using weight_moment p 1).div_const _

theorem noiseBase_fourier (p : ℕ) (s : EV p) :
    𝓕 (noiseBase p) s = charFun (compactNoise p) ((-2*π) • s) := by
  rw [fourier_wave, charFun_apply, compactNoise,
    integral_withDensity_eq_integral_toReal_smul (noise_meas p).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (noise_nonnegative _ _), Complex.real_smul, mul_comm]
  simp only [noiseBase, wave, real_inner_comm x ((-2*π) • s)]

theorem noiseBase_band (p : ℕ) (s : EV p) (far : 4 ≤ ‖s‖) : 𝓕 (noiseBase p) s = 0 := by
  rw [noiseBase_fourier]
  apply compactNoise_band
  rw [norm_smul, Real.norm_eq_abs, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*π)]
  nlinarith only [mul_le_mul_of_nonneg_left far (by positivity : 0 ≤ 2*π)]

theorem noiseBase_spectrum_cont (p : ℕ) : Continuous (𝓕 (noiseBase p)) := by
  apply (Real.contDiff_fourierIntegral (N:=0) _).continuous
  intro j hj
  have hj0 : j = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast hj)
  subst j
  simpa only [pow_zero, one_mul] using (noiseBase_int p).ofReal.norm

theorem noiseBase_spectrum_int (p : ℕ) : Integrable (𝓕 (noiseBase p)) := by
  apply (noiseBase_spectrum_cont p).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EV p) 4)
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_ge fun h => hs (noiseBase_band p s h)

#print axioms noiseBase_spectrum_int
end SelfNormalized.TwoRunBounds
end
