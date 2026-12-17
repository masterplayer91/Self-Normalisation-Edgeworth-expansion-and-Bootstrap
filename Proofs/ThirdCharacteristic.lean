import EmpiricalGroupFrequency
import PopulationMatchedRows
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
def quad (t:ℝ) : ℂ := 1+(t:ℂ)*Complex.I-(t^2:ℝ)/2

/-- Third absolute moments suffice at every purely imaginary argument. -/
theorem cubic_phase (t:ℝ) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-quad t‖≤4*|t|^3 := by
  let z:ℂ:=(t:ℂ)*Complex.I
  have nz : ‖z‖=|t| := by simp [z]
  have q : quad t=1+z+z^2/2:=by
    dsimp [quad,z];push_cast;rw [mul_pow,Complex.I_sq];ring
  rw [q]
  by_cases small:|t|≤1
  · have h:=AuditRevision.complex_fourth_remainder z
    have zr : z.re=0:=by simp [z]
    rw [zr,max_self,Real.exp_zero,mul_one,nz] at h
    have b:=norm_add_le (Complex.exp z-(1+z+z^2/2+z^3/6)) (z^3/6)
    have e:Complex.exp z-(1+z+z^2/2+z^3/6)+(z^3/6)=Complex.exp z-(1+z+z^2/2):=by ring
    rw [e,norm_div,norm_pow,nz] at b
    norm_num at b
    have t4:=mul_le_mul_of_nonneg_left small (pow_nonneg (abs_nonneg t) 3)
    nlinarith only [h,b,t4,pow_nonneg (abs_nonneg t) 3]
  · have t1:=le_of_lt (lt_of_not_ge small)
    have t2:1≤|t|^2:=one_le_pow₀ t1
    have t3:1≤|t|^3:=one_le_pow₀ t1
    have t23:|t|^2≤|t|^3:=pow_le_pow_right₀ t1 (by decide:2≤3)
    have t13:|t|≤|t|^3:=by simpa using pow_le_pow_right₀ t1 (by decide:1≤3)
    have b:=norm_sub_le (Complex.exp z) (1+z+z^2/2)
    have c:=norm_add_le (1+z) (z^2/2)
    have d:=norm_add_le (1:ℂ) z
    rw [norm_one,nz] at d
    rw [norm_div,norm_pow,nz] at c
    norm_num at c
    rw [show ‖Complex.exp z‖=1 from Complex.norm_exp_ofReal_mul_I t] at b
    change ‖Complex.exp z-(1+z+z^2/2)‖≤_
    linarith only [b,c,d,t3,t23,t13,sq_abs t]

variable {Ω:Type*} [MeasurableSpace Ω]
def wave (μ:Measure Ω) (X:Ω→ℝ) (t:ℝ) : ℂ:=∫x,Complex.exp (((t*X x:ℝ):ℂ)*Complex.I) ∂μ

/-- The characteristic function of a true scalar projection, compared with
its quadratic moment polynomial. No assumption on its frequencies. -/
theorem row_wave (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→ℝ) (mx:Measurable X)
    (i1:Integrable X μ)(i2:Integrable (fun x=>X x^2) μ)(i3:Integrable (fun x=>|X x|^3) μ)
    (t:ℝ) :
    ‖wave μ X t-(1+((t*(∫x,X x ∂μ):ℝ):ℂ)*Complex.I-((t^2*(∫x,X x^2 ∂μ):ℝ):ℂ)/2)‖ ≤
      4*|t|^3*(∫x,|X x|^3 ∂μ) := by
  let sq:=fun x=>X x^2
  let l:ℂ:=(t:ℂ)*Complex.I
  let c:ℂ:=(t:ℂ)^2/2
  have ix:Integrable (fun x=>(X x:ℂ)) μ:=Complex.ofRealCLM.integrable_comp i1
  have iq:Integrable (fun x=>(sq x:ℂ)) μ:=Complex.ofRealCLM.integrable_comp i2
  have ew:Integrable (fun x=>Complex.exp (((t*X x:ℝ):ℂ)*Complex.I)) μ:=by
    have m : Measurable (fun x=>Complex.exp (((t*X x:ℝ):ℂ)*Complex.I)) := by fun_prop
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' m.aestronglyMeasurable
    filter_upwards with x; exact (Complex.norm_exp_ofReal_mul_I _).le
  have idq (x:Ω):quad (t*X x)=1+l*(X x:ℂ)-c*(sq x:ℂ):=by dsimp [quad,l,c,sq];push_cast;ring
  have il:Integrable (fun x=>1+l*(X x:ℂ)) μ := (integrable_const 1).add (ix.const_mul l)
  have it:Integrable (fun x=>quad (t*X x)) μ:= by simp_rw [idq];exact il.sub (iq.const_mul c)
  have e:(∫x,quad (t*X x) ∂μ)=1+((t*(∫x,X x ∂μ):ℝ):ℂ)*Complex.I-((t^2*(∫x,X x^2 ∂μ):ℝ):ℂ)/2:=by
    simp_rw [idq];rw [integral_sub il (iq.const_mul c),integral_add (integrable_const _) (ix.const_mul l)]
    rw [integral_const_mul,integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,integral_const]
    simp only [measureReal_univ_eq_one,one_smul,l,c,sq];push_cast;ring
  unfold wave;rw [←e,←integral_sub ew it]
  apply (norm_integral_le_of_norm_le (i3.const_mul (4*|t|^3)) _).trans_eq
  · exact integral_const_mul _ _
  · filter_upwards with x
    simpa only [abs_mul,mul_pow,mul_assoc] using cubic_phase (t*X x)

theorem power_comparison {a b:ℂ}{r:ℝ}(ar:‖a‖≤r)(br:‖b‖≤r)(m:ℕ):
    ‖a^(m+1)-b^(m+1)‖≤(m+1:ℕ)*r^m*‖a-b‖ := by
  have rp:0≤r:=(norm_nonneg _).trans ar
  induction m with
  | zero => simp
  | succ k ih =>
    have eq:a^(k+1+1)-b^(k+1+1)=(a^(k+1)-b^(k+1))*a+b^(k+1)*(a-b):=by ring
    rw [eq];apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_pow]
    have h:=mul_le_mul ih ar (norm_nonneg _) (by positivity)
    have g:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) br (k+1)) (norm_nonneg (a-b))
    push_cast at h ⊢
    simp only [pow_succ r k] at g ⊢
    nlinarith only [h,g]

/-- Damped Lindeberg comparison of n actual iid characteristic functions.
The two scalar projections can be defined on different row spaces. -/
theorem matched_wave_powers {Λ:Type*}[MeasurableSpace Λ]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure Λ) [IsProbabilityMeasure ν]
    (X:Ω→ℝ)(Z:Λ→ℝ)(mx:Measurable X)(mz:Measurable Z)
    (x1:Integrable X μ)(z1:Integrable Z ν)
    (x2:Integrable (fun x=>X x^2) μ)(z2:Integrable (fun x=>Z x^2) ν)
    (x3:Integrable (fun x=>|X x|^3) μ)(z3:Integrable (fun x=>|Z x|^3) ν)
    (mean:(∫x,X x ∂μ)=∫x,Z x ∂ν)(variance:(∫x,X x^2 ∂μ)=∫x,Z x^2 ∂ν)
    (t:ℝ) (m:ℕ) {r:ℝ}(xd:‖wave μ X t‖≤r)(zd:‖wave ν Z t‖≤r):
    ‖(wave μ X t)^(m+1)-(wave ν Z t)^(m+1)‖≤
      (m+1:ℕ)*r^m*(4*|t|^3)*((∫x,|X x|^3 ∂μ)+(∫x,|Z x|^3 ∂ν)) := by
  have ex:=row_wave μ X mx x1 x2 x3 t
  have ez:=row_wave ν Z mz z1 z2 z3 t
  rw [mean,variance] at ex
  let L:=1+((t*(∫x,Z x ∂ν):ℝ):ℂ)*Complex.I-((t^2*(∫x,Z x^2 ∂ν):ℝ):ℂ)/2
  have tri:=norm_sub_le_norm_sub_add_norm_sub (wave μ X t) L (wave ν Z t)
  rw [norm_sub_rev L] at tri
  have er : ‖wave μ X t-wave ν Z t‖≤4*|t|^3*((∫x,|X x|^3 ∂μ)+(∫x,|Z x|^3 ∂ν)):=by
    dsimp [L] at tri;linarith only [tri,ex,ez]
  apply (power_comparison xd zd m).trans
  have rp:0≤r:=(norm_nonneg _).trans xd
  exact (mul_le_mul_of_nonneg_left er (show 0≤(m+1:ℕ)*r^m by positivity)).trans_eq (by ring)
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.matched_wave_powers
