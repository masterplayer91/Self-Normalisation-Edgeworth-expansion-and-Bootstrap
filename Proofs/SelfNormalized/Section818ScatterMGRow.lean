import SelfNormalized.Section818ScatterMGInt
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

variable {z u R:ℝ}

theorem exp_mixed_price {x y T S:ℝ} (xb:|x|≤T) (yb:|y|≤S) :
    exp (x+y) ≤ exp x + y + (exp T*|x| *|y| + exp T*exp S*y^2):=by
  have h₁:=mul_le_mul_of_nonneg_left (exp_second_price yb) (exp_nonneg x)
  have h₂:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans xb))
    (show 0≤exp S*y^2 by positivity)
  have h₃:=mul_le_mul_of_nonneg_right (exp_linear_price xb) (abs_nonneg y)
  rw [←abs_mul] at h₃
  rw [exp_add]
  linarith only [h₁,h₂,h₃,le_abs_self ((exp x-1)*y)]

theorem pointwise (bn:0≤B) (zr:|z|≤R) (ur:|u|≤R) {w:ℝ} (hw:|w|≤B):
    exp (z*w+u*w^2) ≤ exp (z*w)+u*w^2 +
      (crossFee B R*|z| *|u| + squareFee B R*u^2):=by
  have a:|z*w| ≤ |z| *B:=by rw [abs_mul];exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have b:|u*w^2| ≤ |u| *B^2:=by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 2) (abs_nonneg _)
  have e:=exp_mixed_price (a.trans (mul_le_mul_of_nonneg_right zr bn))
    (b.trans (mul_le_mul_of_nonneg_right ur (sq_nonneg B)))
  refine e.trans (add_le_add le_rfl ?_)
  have p:=mul_le_mul (mul_le_mul_of_nonneg_left a (exp_nonneg (R*B))) b
    (abs_nonneg _) (by positivity)
  have q:=pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow |u|,sq_abs] at q
  exact (add_le_add p (mul_le_mul_of_nonneg_left q (by positivity:
    0≤exp (R*B)*exp (R*B^2)))).trans_eq (by unfold crossFee squareFee;ring)

theorem exp_base (wt:weightClass ν B) (bn:0≤B) (zr:|z|≤R):
    (∫w,exp (z*w) ∂(ν:Measure ℝ)) ≤ 1+z^2/2+linearFee B R*|z|^3:=by
  have h := raw_factor_quadratic ν wt z 0
  have id : rawFactor ν z 0 = (normalizer ν z:ℂ) := by
    unfold rawFactor normalizer
    rw [←integral_complex_ofReal]
    congr 1;funext w
    simp only [rowWave,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  rw [id] at h
  simp only [waveArgument,Complex.ofReal_zero,zero_mul,add_zero,
    ←Complex.ofReal_pow,←Complex.ofReal_ofNat,←Complex.ofReal_div,
    ←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h
  have b := (le_abs_self _).trans h
  have a:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right zr bn))
    (show 0≤(4+exp 1)*B^3*|z|^3 by positivity)
  unfold normalizer at b
  unfold linearFee
  linarith only [a,b]

def factor (ν:ProbabilityMeasure ℝ) (z u:ℝ):=
  ∫w,exp (z*w+u*w^2) ∂(ν:Measure ℝ)

theorem exp_row (wt:weightClass ν B) (bn:0≤B) (zr:|z|≤R) (ur:|u|≤R):
    factor ν z u ≤ exp (z^2/2+u+linearFee B R*|z|^3+
      crossFee B R*|z| *|u| + squareFee B R*u^2):=by
  let μ:Measure ℝ:=ν
  have fi:Integrable (fun w=>exp (z*w+u*w^2)) μ:=by
    simpa [tilt,μ] using (tilt_price wt (z:ℂ) (-(u:ℂ))).1
  have zi:Integrable (fun w=>exp (z*w)) μ:=by
    simpa [tilt,μ] using (tilt_price wt (z:ℂ) 0).1
  have wi:Integrable (fun w:ℝ=>w^2) μ:=by
    refine (integrable_const (B^2)).mono' (by fun_prop) ?_
    filter_upwards [wt.2.2] with w hw
    rw [Real.norm_eq_abs,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  let a:=crossFee B R*|z| *|u| + squareFee B R*u^2
  have ui:Integrable (fun w=>u*w^2) μ:=wi.const_mul u
  have yi:Integrable (fun w=>exp (z*w)+u*w^2) μ:=zi.add ui
  have h:factor ν z u ≤ ∫w,exp (z*w)+u*w^2+a ∂μ:=by
    refine integral_mono_ae fi (yi.add (integrable_const _)) ?_
    filter_upwards [wt.2.2] with w hw
    exact pointwise bn zr ur hw
  rw [integral_add yi (integrable_const _),integral_add zi ui,
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul] at h
  unfold μ a at h
  rw [wt.2.1] at h
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [h,exp_base wt bn zr]

end OrdinaryWildThreeHalves.EvenFit.Scatter
