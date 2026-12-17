import ThirdCharacteristic
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalThird
variable {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
/-- Local quadratic damping from the first three moments alone, including
lattice distributions. The radius is explicit in the directional third moment. -/
theorem moment_damping (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→ℝ) (mx:Measurable X)
    (i1:Integrable X μ)(i2:Integrable (fun x=>X x^2) μ)(i3:Integrable (fun x=>|X x|^3) μ)
    (mean:(∫x,X x ∂μ)=0) {v t:ℝ}(var:(∫x,X x^2 ∂μ)=v)
    (small:t^2*v≤2)(win:16*|t| *(∫x,|X x|^3 ∂μ)≤v) :
    ‖wave μ X t‖≤Real.exp (-(t^2*v/4)) := by
  have h:=row_wave μ X mx i1 i2 i3 t
  rw [mean,var] at h
  let a:=1-t^2*v/2
  have a0:0≤a:=by dsimp [a];linarith
  have eq: (1+((t*0:ℝ):ℂ)*Complex.I-((t^2*v:ℝ):ℂ)/2)=(a:ℂ):=by dsimp [a];push_cast;ring
  rw [eq] at h
  have b:=norm_add_le (wave μ X t-(a:ℂ)) (a:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a0] at b
  have t2:=mul_le_mul_of_nonneg_left win (sq_nonneg |t|)
  have e:t^2=|t|^2:=(sq_abs t).symm
  apply (le_trans _ (add_one_le_exp (-(t^2*v/4))))
  dsimp [a] at b
  nlinarith only [h,b,t2,congrArg (fun s:ℝ=>s*v) e]

/-- Non-asymptotic Fourier comparison at the n^(-1/2) scaling. Both row
distributions may be discrete. Only centeredness, matched variance and
the two third absolute moments enter the admissible window or the error. -/
theorem normalized_wave_comparison (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure Λ) [IsProbabilityMeasure ν]
    (X:Ω→ℝ)(Z:Λ→ℝ)(mx:Measurable X)(mz:Measurable Z)
    (x1:Integrable X μ)(z1:Integrable Z ν)
    (x2:Integrable (fun x=>X x^2) μ)(z2:Integrable (fun x=>Z x^2) ν)
    (x3:Integrable (fun x=>|X x|^3) μ)(z3:Integrable (fun x=>|Z x|^3) ν)
    (meanX:(∫x,X x ∂μ)=0)(meanZ:(∫x,Z x ∂ν)=0)
    (v:ℝ)(vX:(∫x,X x^2 ∂μ)=v)(vZ:(∫x,Z x^2 ∂ν)=v)
    (n:ℕ)(hn:2≤n)(u:ℝ) :
    let h:=(Real.sqrt n)⁻¹
    let M:=(∫x,|X x|^3 ∂μ)+(∫x,|Z x|^3 ∂ν)
    (h*u)^2*v≤2 → 16*|h*u| *M≤v →
      ‖(wave μ X (h*u))^n-(wave ν Z (h*u))^n‖ ≤
        4*M*h*|u|^3*Real.exp (-(u^2*v/8)) := by
  intro h M sm wn
  have vp:0≤v:=by rw [←vX];exact integral_nonneg (fun x=>sq_nonneg _)
  have xx:0≤∫x,|X x|^3 ∂μ:=integral_nonneg (fun x=>pow_nonneg (abs_nonneg _) _)
  have zz:0≤∫x,|Z x|^3 ∂ν:=integral_nonneg (fun x=>pow_nonneg (abs_nonneg _) _)
  have mp:0≤M:=add_nonneg xx zz
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have hp:0<h:=inv_pos.mpr (Real.sqrt_pos.2 np)
  have scale:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,Real.sq_sqrt np.le];field_simp
  have dwX:=moment_damping μ X mx x1 x2 x3 meanX vX sm
    ((mul_le_mul_of_nonneg_left (show (∫x,|X x|^3 ∂μ)≤M by dsimp [M];linarith) (by positivity)).trans wn)
  have dwZ:=moment_damping ν Z mz z1 z2 z3 meanZ vZ sm
    ((mul_le_mul_of_nonneg_left (show (∫x,|Z x|^3 ∂ν)≤M by dsimp [M];linarith) (by positivity)).trans wn)
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  have b:=matched_wave_powers μ ν X Z mx mz x1 z1 x2 z2 x3 z3
    (meanX.trans meanZ.symm) (vX.trans vZ.symm) (h*u) m dwX dwZ
  change ‖_‖≤((m+1:ℕ):ℝ)*Real.exp (-((h*u)^2*v/4))^m*(4*|h*u|^3)*M at b
  have small:(1/2:ℝ)≤(m:ℝ)*h^2:=by
    have m1:1≤(m:ℝ):=by exact_mod_cast (by omega:1≤m)
    push_cast at scale
    nlinarith only [scale,mul_le_mul_of_nonneg_right m1 (sq_nonneg h)]
  have expb:Real.exp (-((h*u)^2*v/4))^m≤Real.exp (-(u^2*v/8)):=by
    rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg u) vp)]
  have scale3:((m+1:ℕ):ℝ)*h^3=h := by nlinarith only [congrArg (fun x:ℝ=>x*h) scale]
  rw [abs_mul,abs_of_pos hp] at b
  apply b.trans
  calc _ = (4*M*h*|u|^3)*Real.exp (-((h*u)^2*v/4))^m:=by
             linear_combination (4*M*|u|^3*Real.exp (-((h*u)^2*v/4))^m)*scale3
       _ ≤ _:=mul_le_mul_of_nonneg_left expb (by positivity)
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.normalized_wave_comparison
