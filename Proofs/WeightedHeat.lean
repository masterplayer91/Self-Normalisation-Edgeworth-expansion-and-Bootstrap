import UniformImage
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace SelfNormalized.BlockFourier
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [MeasurableSpace E] [BorelSpace E]

def heat (s:ℝ)(z:E):ℝ:=Real.exp (-s*‖z‖^2)
def absorb (r:ℕ)(s:ℝ):ℝ:=1+(2/s)^r*(r.factorial:ℝ)
def grav {E:Type*} [AddCommGroup E][Module ℝ E](s:ℝ):ℝ:=(Real.pi/s)^((Module.finrank ℝ E:ℝ)/2)
def heatCost (E:Type*) [AddCommGroup E][Module ℝ E] (r:ℕ)(s:ℝ):ℝ:=absorb r s*grav (E:=E) (s/2)

theorem heat_integrable {s:ℝ}(hp:0<s):Integrable (heat (E:=E) s):=by
  have h:=(GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=E) (b:=(s:ℂ)) (by exact_mod_cast hp) 0 (0:E)).norm
  change Integrable (fun z:E=>Real.exp (-s*‖z‖^2))
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using h

/-- The exponential weight absorbs every fixed Fourier derivative, with
only a polynomial cost in inverse smoothing bandwidth. -/
theorem heat_absorbs (r:ℕ)(s:ℝ)(sp:0<s)(z:E):
    ‖z‖^r*heat s z≤absorb r s*heat (s/2) z:=by
  let x:=‖z‖
  let t:=(s/2)*x^2
  have t0:0≤t:=by dsimp [t];positivity
  have f0:0<(r.factorial:ℝ):=by positivity
  have pow: t^r≤(r.factorial:ℝ)*Real.exp t:=by
    have a:=(div_le_iff₀ f0).mp (Real.pow_div_factorial_le_exp t t0 r)
    linarith
  have xm:x^r≤1+(x^2)^r:=by
    by_cases h:x≤1
    · exact (pow_le_one₀ (norm_nonneg z) h).trans (le_add_of_nonneg_right (by positivity))
    · have h1:1≤x:=le_of_not_ge h
      have xx:x≤x^2:=by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h1)]
      exact (pow_le_pow_left₀ (norm_nonneg z) xx r).trans (le_add_of_nonneg_left (by norm_num))
  have eqn:(x^2)^r=(2/s)^r*t^r:=by rw [←mul_pow];congr 1;dsimp [t];field_simp;ring
  rw [eqn] at xm
  have u: x^r≤absorb r s*Real.exp t:=by
    have c:=mul_le_mul_of_nonneg_left pow (by positivity : 0≤(2/s)^r)
    dsimp [absorb];nlinarith only [xm,Real.one_le_exp t0,c]
  have parts:heat s z=Real.exp (-t)*heat (s/2) z:=by
    rw [heat,heat,←Real.exp_add];congr 1;dsimp [t,x];ring
  have b:x^r*Real.exp (-t)≤absorb r s:=by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)];exact u
  rw [parts,←mul_assoc];exact mul_le_mul_of_nonneg_right b (Real.exp_pos _).le

theorem weighted_heat (r:ℕ)(s:ℝ)(sp:0<s):
    Integrable (fun z:E=>‖z‖^r*heat s z) ∧
    (∫z:E,‖z‖^r*heat s z)≤heatCost E r s:=by
  let G:=fun z:E=>‖z‖^r*heat s z
  have ia:Integrable (fun z:E=>absorb r s*heat (s/2) z):=(heat_integrable (by linarith : 0<s/2)).const_mul _
  have gp(z:E):0≤G z:=mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have cmp(z:E):‖G z‖≤absorb r s*heat (s/2) z:=by rw [Real.norm_eq_abs,abs_of_nonneg (gp z)];exact heat_absorbs r s sp z
  have i:Integrable G:=ia.mono' (by apply Continuous.aestronglyMeasurable;dsimp [G,heat];fun_prop) (ae_of_all _ cmp)
  refine ⟨i,?_⟩
  apply (integral_mono i ia (heat_absorbs r s sp)).trans_eq
  rw [integral_const_mul]
  change _=absorb r s*grav (E:=E) (s/2)
  congr 1
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm (by linarith : 0<s/2)
end SelfNormalized.BlockFourier
