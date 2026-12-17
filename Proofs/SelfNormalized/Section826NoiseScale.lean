import SelfNormalized.Section826NoiseBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.EmpiricalOrdinary SelfNormalized.OrdinaryCLT
set_option maxHeartbeats 1200000
variable {p n : ℕ}

variable {r : ℝ}

/-- Spatial dilation by r about zero. -/
def noiseSpatial (p : ℕ) (r : ℝ) (x : EV p) : ℝ :=
  (r^p)⁻¹ * normalizedNoise p (r⁻¹ • x)

/-- Fourier coefficient in the convention with phase +i⟪s,x⟫ and Lebesgue
measure ds. The factor converts from the Fourier transform's 2π convention. -/
def noiseFrequency (p : ℕ) (r : ℝ) (s : EV p) : ℂ :=
  ((((2*π)⁻¹)^p : ℝ) : ℂ) * 𝓕 (noiseBase p) (((2*π)⁻¹*r) • s)

theorem noiseSpatial_cont (p : ℕ) (r : ℝ) : Continuous (noiseSpatial p r) :=
  continuous_const.mul ((noiseBase_real_cont p).comp (continuous_const.smul continuous_id))

theorem noiseSpatial_nonneg (p : ℕ) (rp : 0 < r) (x : EV p) : 0 ≤ noiseSpatial p r x :=
  mul_nonneg (by positivity) (noise_nonnegative _ _)

theorem noiseSpatial_int (p : ℕ) (rp : 0 < r) : Integrable (noiseSpatial p r) :=
  ((noiseBase_int p).comp_smul (inv_ne_zero rp.ne')).const_mul _

theorem noiseSpatial_mass (p : ℕ) (rp : 0 < r) : (∫ x, noiseSpatial p r x) = 1 := by
  unfold noiseSpatial
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ rp.le,
    noiseBase_mass, smul_eq_mul, mul_one, finrank_euclideanSpace_fin,
    inv_mul_cancel₀ (pow_ne_zero p rp.ne')]

def noiseMoment (p : ℕ) := ∫ x, ‖x‖ * normalizedNoise p x

theorem noiseMoment_nn (p : ℕ) : 0 ≤ noiseMoment p :=
  integral_nonneg (fun x => mul_nonneg (norm_nonneg x) (noise_nonnegative p x))

theorem noiseSpatial_moment (p : ℕ) (rp : 0 < r) :
    Integrable (fun x => ‖x‖ * noiseSpatial p r x) ∧
    (∫ x, ‖x‖ * noiseSpatial p r x) = r * noiseMoment p := by
  let F := fun x : EV p => ‖x‖ * normalizedNoise p x
  have eq : (fun x => ‖x‖ * noiseSpatial p r x) = fun x => (r*(r^p)⁻¹) * F (r⁻¹ • x) := by
    funext x
    simp only [noiseSpatial, F, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr rp)]
    field_simp; ring
  rw [eq]
  refine ⟨((noiseBase_first p).comp_smul (inv_ne_zero rp.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F rp.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change r * (r ^ p)⁻¹ * (r ^ p * noiseMoment p) = r * noiseMoment p
  field_simp; ring

theorem noiseFrequency_cont (p : ℕ) (r : ℝ) : Continuous (noiseFrequency p r) :=
  continuous_const.mul ((noiseBase_spectrum_cont p).comp (continuous_const.smul continuous_id))

theorem noiseFrequency_int (p : ℕ) (rp : 0 < r) : Integrable (noiseFrequency p r) :=
  ((noiseBase_spectrum_int p).comp_smul (show (2*π)⁻¹*r ≠ 0 by positivity)).const_mul _

theorem noiseFrequency_bound (p : ℕ) (r : ℝ) (s : EV p) : ‖noiseFrequency p r s‖ ≤ 1 := by
  have h : (2*π)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith [Real.two_le_pi]
  rw [noiseFrequency, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2*π)⁻¹)^p), noiseBase_fourier]
  exact mul_le_one₀ (pow_le_one₀ (by positivity) h) (norm_nonneg _) (norm_charFun_le_one _)

theorem noiseFrequency_zero (p : ℕ) (rp : 0 < r) (s : EV p) (large : 8*π ≤ r * ‖s‖) :
    noiseFrequency p r s = 0 := by
  unfold noiseFrequency
  rw [noiseBase_band, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2*π)⁻¹*r),
    mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith only [large]

/-- Exact inversion after dilation, including the Lebesgue measure Jacobian. -/
theorem noiseFrequency_inversion (p : ℕ) (rp : 0 < r) (y : EV p) :
    (∫ s, noiseFrequency p r s * wave s y) = (noiseSpatial p r y : ℂ) := by
  let c := (2*π)⁻¹
  have cp : 0 < c := by dsimp [c]; positivity
  let F := fun t : EV p => wave ((2*π) • (r⁻¹ • y)) t * 𝓕 (noiseBase p) t
  have inv : (∫ t, F t) = noiseBase p (r⁻¹ • y) := by
    unfold F
    rw [← inverse_wave]
    exact (noiseBase_int p).ofReal.fourier_inversion (noiseBase_spectrum_int p)
      (noiseBase_cont p).continuousAt
  have eq (s : EV p) : noiseFrequency p r s * wave s y = (c^p : ℝ) * F ((c*r) • s) := by
    have phase : wave ((2*π) • (r⁻¹ • y)) ((c*r) • s) = wave s y := by
      simp only [wave, real_inner_smul_left, real_inner_smul_right, real_inner_comm y s]
      congr 3
      dsimp [c]
      field_simp; ring
    unfold F
    rw [phase]
    change ((c^p : ℝ) : ℂ) * 𝓕 (noiseBase p) ((c*r) • s) * wave s y = _
    ring
  simp_rw [eq]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F (c*r)
    (hR:=by positivity), inv, finrank_euclideanSpace_fin, Complex.real_smul]
  simp only [noiseBase, noiseSpatial, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  simp only [mul_pow]
  field_simp; ring

#print axioms noiseSpatial_moment
#print axioms noiseFrequency_inversion
end SelfNormalized.TwoRunBounds
end
