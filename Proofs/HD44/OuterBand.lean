import HD44.ScaleTransform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Window
open Mill GaussianPair
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f w : Ω → ℝ} {q : ℝ}

def lastFrequency (r : ℝ) := √(4*log (1+2/r)) / r
def band (r : ℝ) := (Set.Icc (-1:ℝ) 1)ᶜ ∩ {z : ℝ | |z| ≤ lastFrequency r}
def outer (r z : ℝ) := (1+2/r)⁻¹ * gaussianPDFReal 0 1 (r/2*z)

theorem tail_kernel (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (rp : 0 < r) {z : ℝ} (hz : lastFrequency r < |z|) :
    kernel μ f r z ≤ outer r z := by
  have h : ‖FT μ f (fun _ => 1) z‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [wave_norm]
  apply (mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) h).trans
  unfold outer
  rw [density,density,←exp_log (by positivity : 0 < 1+2/r),←exp_neg,
      mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left _ dens0_pos.le
  apply exp_le_exp.mpr
  have ll : 0 ≤ log (1+2/r) := log_nonneg (by linarith [show 0 < 2/r by positivity])
  have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((div_lt_iff₀ rp).mp hz).le 2
  rw [sq_sqrt (by positivity),mul_pow,sq_abs] at u
  linarith only [u,ll]

theorem tail_mass (rp : 0 < r) :
    Integrable (outer r) ∧ (∫ z,outer r z) ≤ 1 := by
  have t : 0 < r/2 := by positivity
  refine ⟨((integrable_gaussianPDFReal 0 1).comp_mul_left' t.ne').const_mul _,?_⟩
  unfold outer
  rw [integral_const_mul,Measure.integral_comp_mul_left,integral_gaussianPDFReal_eq_one 0
    (by norm_num : (1:NNReal) ≠ 0),smul_eq_mul,mul_one,abs_inv,abs_of_pos t,inv_div]
  rw [inv_mul_le_iff₀ (by positivity : 0 < 1+2/r)]
  linarith

theorem except_band (μ : Measure Ω) [IsProbabilityMeasure μ] (mf : Measurable f)
    (rp : 0 < r) : (∫ z in (Set.Icc (-1:ℝ) 1)ᶜ, kernel μ f r z) ≤
      (∫ z in band r, kernel μ f r z) + 1 := by
  let S := {z : ℝ | |z| ≤ lastFrequency r}
  have ms : MeasurableSet S := measurableSet_le measurable_id.abs measurable_const
  have i : Integrable (kernel μ f r) := integrand_finite μ mf (BD.const 1) rp
  have nn (z : ℝ) : 0 ≤ outer r z :=
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)
  have e (z : ℝ) : kernel μ f r z ≤ S.indicator (kernel μ f r) z + outer r z := by
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h];exact le_add_of_nonneg_right (nn z)
    rw [Set.indicator_of_not_mem h,zero_add]
    exact tail_kernel μ f rp (lt_of_not_ge h)
  have u := setIntegral_mono_on (s:=(Set.Icc (-1:ℝ) 1)ᶜ) i.integrableOn
    (((i.indicator ms).add (tail_mass rp).1).integrableOn) measurableSet_Icc.compl
    (fun z _ => e z)
  simp only [Pi.add_apply] at u
  rw [integral_add (i.indicator ms).integrableOn (tail_mass rp).1.integrableOn,
    setIntegral_indicator ms] at u
  exact u.trans (add_le_add le_rfl
    ((setIntegral_le_integral (tail_mass rp).1 (ae_of_all _ nn)).trans (tail_mass rp).2))

end Window
end HD44.Six
