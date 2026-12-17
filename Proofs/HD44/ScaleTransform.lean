import HD44.FTFinite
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

def kernel (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) :=
  integrand (FT μ f (fun _ => 1)) r

theorem reweight (iw : Integrable (fun x => exp (w x)) μ) (f : Ω → ℝ) (q t : ℝ) :
    FT μ (fun x => q*f x) (fun x => exp (w x)) t =
    (∫ x, exp (w x) ∂μ) • FT (μ.tilted w) f (fun _ => 1) (q*t) := by
  have hp := integral_exp_pos iw
  unfold FT
  rw [integral_tilted,←integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul,mul_div_cancel₀ _ hp.ne',Complex.real_smul]
  simp only [Complex.ofReal_one,one_mul]
  rw [show t*(q*f x) = q*t*f x by ring]

theorem rescale (iw : Integrable (fun x => exp (w x)) μ) (f : Ω → ℝ)
    (qp : 0 < q) (r : ℝ) :
    (∫ z, integrand (FT μ (fun x => q*f x) (fun x => exp (w x))) r z) =
    (∫ x, exp (w x) ∂μ) * (q⁻¹ * ∫ z,kernel (μ.tilted w) f (r/q) z) := by
  have e := Measure.integral_comp_mul_left (kernel (μ.tilted w) f (r/q)) q
  rw [abs_of_pos (by positivity : 0 < q⁻¹),smul_eq_mul] at e
  rw [←e,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold kernel integrand
  rw [reweight iw,norm_smul,Real.norm_eq_abs,abs_of_pos (integral_exp_pos iw),
    ←mul_assoc (r/q) q z,div_mul_cancel₀ _ qp.ne']
  ring

theorem kernel_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (z r : ℝ) : kernel μ f r z ≤ dens0 := by
  have h : ‖FT μ f (fun _ => 1) z‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [wave_norm]
  unfold kernel integrand
  rw [density]
  apply (mul_le_of_le_one_right (mul_nonneg dens0_pos.le (exp_pos _).le) h).trans
  exact mul_le_of_le_one_right dens0_pos.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (r*z)]))

theorem integral_split (mf : Measurable f) (rp : 0 < r) (a : ℝ) (an : 0 ≤ a) :
    (∫ z,kernel μ f r z) ≤ 2*a*dens0 +
       ∫ z in (Set.Icc (-a) a)ᶜ,kernel μ f r z := by
  have i : Integrable (kernel μ f r) := integrand_finite μ mf (BD.const 1) rp
  rw [←integral_add_compl measurableSet_Icc i]
  refine add_le_add ?_ le_rfl
  have h := setIntegral_mono_on i.integrableOn
    ((integrableOn_const (s:=Set.Icc (-a) a) (C:=dens0)).mpr (.inr measure_Icc_lt_top))
    measurableSet_Icc (fun z _ => kernel_bound μ f z r)
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -a ≤ a),smul_eq_mul] at h
  linarith only [h]

end Window
end HD44.Six
