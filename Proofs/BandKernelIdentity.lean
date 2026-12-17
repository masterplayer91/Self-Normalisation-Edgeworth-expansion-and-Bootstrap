import OrdinaryDesmoothing
open MeasureTheory Real Complex Set Filter
open scoped FourierTransform RealInnerProductSpace BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary
def wave {p:ℕ}(v w:EV p):ℂ:=Complex.exp ((⟪v,w⟫:ℂ)*Complex.I)

theorem wave_norm {p:ℕ}(v w:EV p):‖wave v w‖=1:=by simp [wave,Complex.norm_exp]

theorem fourier_wave {p:ℕ}(g:EV p→ℂ)(t:EV p):
    𝓕 g t=∫x,wave ((-2*Real.pi) • t) x*g x:=by
  rw [Real.fourierIntegral_eq'];apply integral_congr_ae;filter_upwards with x
  simp only [wave,real_inner_smul_left,smul_eq_mul,real_inner_comm t x]

theorem inverse_wave {p:ℕ}(g:EV p→ℂ)(t:EV p):
    𝓕⁻ g t=∫x,wave ((2*Real.pi) • t) x*g x:=by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,fourier_wave]
  have idt:(-2*Real.pi) • (-t)=(2*Real.pi) • t:=by module
  rw [idt]

/-- The Fourier transform of a squared bump transform is its spatial
autocorrelation. Density positivity will follow by taking a real bump. -/
theorem kernel_identity {p:ℕ}(g:EV p→ℂ)(gc:Continuous g)(gi:Integrable g)
    (hc:Continuous (𝓕 g))(hi:Integrable (𝓕 g))(t:EV p):
    (∫x,wave t x*(𝓕 g x*𝓕 g (-x)))=
    ∫y,g y*g (y+(2*Real.pi)⁻¹ • t):=by
  let K:=fun (x y:EV p)=> (𝓕 g x)*g y*wave (t+(2*Real.pi) • y) x
  have mK:Continuous (Function.uncurry K):=by dsimp only [K,wave,Function.uncurry];fun_prop
  have iK:Integrable (Function.uncurry K) (volume.prod volume):=by
    apply (hi.norm.mul_prod gi.norm).mono' mK.aestronglyMeasurable
    filter_upwards with z;dsimp [K,Function.uncurry];rw [norm_mul,wave_norm,norm_mul,mul_one]
  have wave_sum(x y:EV p): wave (t+(2*Real.pi) • y) x=wave t x*wave ((2*Real.pi) • x) y:=by
    dsimp only [wave];rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm y x]
    push_cast;rw [add_mul,Complex.exp_add]
  have ix(x:EV p):(∫y,K x y)=wave t x*(𝓕 g x*𝓕 g (-x)):=by
    have k(y):K x y=(wave t x*(𝓕 g x))*(wave ((2*Real.pi) • x) y*g y):=by dsimp [K];rw [wave_sum];ring
    simp_rw [k];rw [integral_const_mul,fourier_wave g (-x)]
    have p0:(-2*Real.pi) • (-x)=(2*Real.pi) • x:=by module
    rw [p0];ring
  have iy(y:EV p):(∫x,K x y)=g y*g (y+(2*Real.pi)⁻¹ • t):=by
    have v:(2*Real.pi) • (y+(2*Real.pi)⁻¹ • t)=t+(2*Real.pi) • y:=by
      rw [smul_add,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,add_comm]
    have k(x):K x y=g y*(wave (t+(2*Real.pi) • y) x*𝓕 g x):=by dsimp [K];ring
    simp_rw [k];rw [integral_const_mul,←v,←inverse_wave,gi.fourier_inversion hi gc.continuousAt]
  simp_rw [←ix,←iy];exact integral_integral_swap iK

end SelfNormalized.OrdinaryCLT
