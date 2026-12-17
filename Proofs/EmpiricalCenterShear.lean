import EmpiricalProjectedBand
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments Specification EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift PolynomialJitter TrueBoundedComponent
variable {n p k d:ℕ}[NeZero n]

def shear (a:ℝ)(u:ℂ):ℂ:=u+((2*a*u.im:ℝ):ℂ)
theorem shear_upper (a:ℝ)(u:ℂ):‖shear a u‖≤(1+2*|a|)*‖u‖:=by
  apply (norm_add_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),add_mul,one_mul]
  gcongr
  exact Complex.abs_im_le_norm u

theorem shear_lower (a:ℝ)(u:ℂ):‖u‖≤(1+2*|a|)*‖shear a u‖:=by
  have inv:shear (-a) (shear a u)=u:=by apply Complex.ext <;>simp [shear]<;>ring
  simpa [inv] using shear_upper (-a) (shear a u)

private theorem inner_lift (u:ℂ)(z:ℝ):⟪lift₂ z,u⟫=u.re*z+u.im*z^2:=by
  rw [Complex.inner];simp [lift₂,pt,Complex.mul_re,pow_two,Complex.mul_im]
  <;>ring

private theorem phase_shift (u:Plane)(a z:ℝ):
    Complex.exp (((⟪lift₂ (z+a),u⟫:ℝ):ℂ)*Complex.I)=
      Complex.exp (((⟪lift₂ z,shear a u⟫:ℝ):ℂ)*Complex.I)*Complex.exp (((u.re*a+u.im*a^2:ℝ):ℂ)*Complex.I):=by
  rw [←Complex.exp_add]
  simp only [inner_lift,shear,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  push_cast;ring_nf

theorem char_translate (x:Rows n p)(m:V p)(j:Fin p)(u:Plane):
    ‖charFun (liftLaw (translateFit x m) j) u‖=‖charFun (liftLaw (translateFit x 0) j) (shear (m j) u)‖:=by
  have integ (w:V p)(v:Plane):charFun (liftLaw (translateFit x w) j) v=
      ∫i:Fin n,Complex.exp (((⟪lift₂ (x i j+w j),v⟫:ℝ):ℂ)*Complex.I) ∂indexLaw n:=by
    unfold charFun liftLaw translateFit
    rw [integral_map (show Measurable (fun y:V p=>lift₂ (y j)) by unfold lift₂ pt;fun_prop).aemeasurable
      (show Continuous (fun y:Plane=>Complex.exp (((⟪y,v⟫:ℝ):ℂ)*Complex.I)) by fun_prop).measurable.aestronglyMeasurable,
      integral_map (measurable_of_finite _).aemeasurable]
    · rfl
    · apply Continuous.aestronglyMeasurable;unfold lift₂ pt;fun_prop
  rw [integ,integ]
  simp only [Pi.zero_apply,add_zero]
  simp_rw [phase_shift]
  rw [integral_mul_const,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem fitted_shear_gap (F:Frame p k d)(hd:2≤d)(x:Rows n p)
    {K W a R ρ e B:ℝ} (good:goodSample F K W a R ρ e x)(small:e≤1)(W0:0≤W)
    (B0:0≤B)(center:∀j,|centerShift x j|≤B)(j:Fin p)(u:Plane)
    (lo:(1+2*B)*(2*a)≤‖u‖)(hi:(1+2*B)*‖u‖≤R):
    ‖charFun (liftLaw (fitted x) j) u‖≤ρ+e:=by
  have id:fitted x=translateFit x (centerShift x):=by unfold fitted translateFit;congr 1;funext i j;dsimp [centered,centerShift];ring
  rw [id,char_translate]
  apply projected_char F hd _ _ (whole_band_shift F x good small 0 (by simpa only [norm_zero] using W0))
  · have lower:=shear_lower (centerShift x j) u
    have nb:=mul_le_mul_of_nonneg_right (show 1+2*|centerShift x j|≤1+2*B by linarith [center j]) (norm_nonneg (shear (centerShift x j) u))
    exact le_of_mul_le_mul_left (lo.trans (lower.trans nb)) (by linarith)
  · exact (shear_upper _ _).trans ((mul_le_mul_of_nonneg_right (by linarith [center j]) (norm_nonneg u)).trans hi)

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.fitted_shear_gap
