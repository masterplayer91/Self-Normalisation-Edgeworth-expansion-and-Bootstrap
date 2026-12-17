import PairedMomentBudget
open MeasureTheory Real Complex
noncomputable section
namespace SelfNormalized.EmpiricalCube

/-- Second, third and fourth radial moments of one genuine (possibly
discrete) row, including the fourth-moment interpolation used for fitting
a centered quadratic. -/
theorem radial_interpolation {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (t:Ω→ℝ)(tm:Measurable t){B:ℝ}(tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B):
    (∫x,t x^3 ∂μ) ≤ sqrt (∫x,t x^2 ∂μ)*sqrt (∫x,t x^4 ∂μ):=by
  have i:MemLp t 2 μ:=MemLp.of_bound tm.aestronglyMeasurable B
    (by filter_upwards [tp,tb] with x hx hy;simpa [Real.norm_eq_abs,abs_of_nonneg hx] using hy)
  have j:MemLp (fun x=>t x^2) 2 μ:=MemLp.of_bound (tm.pow_const 2).aestronglyMeasurable (B^2)
    (by filter_upwards [tp,tb] with x hx hy;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ hx hy 2)
  have c:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two (f:=t) (g:=fun x=>t x^2)
    tp (ae_of_all _ (fun x=>sq_nonneg (t x))) (by simpa using i) (by simpa using j)
  simp only [rpow_two,←sqrt_eq_rpow] at c
  simp_rw [show ∀x,t x*t x^2=t x^3 by intro x;ring,show ∀x,(t x^2)^2=t x^4 by intro x;ring] at c
  exact c

/-- Moment estimates for the even covariance term and odd joint skew term
in the actual opposite row transforms, valid without any polynomial in the
dimension being absorbed into the Fourier frequency. -/
theorem centered_row_coefficients {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (U V:Ω→ℂ)(t:Ω→ℝ)(um:Measurable U)(vm:Measurable V)(tm:Measurable t)
    {K B:ℝ}(kp:0≤K)(tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B)
    (ub:∀ᵐx ∂μ,‖U x‖≤K*t x)(vb:∀ᵐx ∂μ,‖V x‖≤K*(t x)^2)
    (cu:(∫x,U x ∂μ)=0)(cv:(∫x,V x ∂μ)=0):
    let b:=∫x,V x+(U x)^2/2 ∂μ
    let k:=∫x,U x+U x*V x+(U x)^3/6 ∂μ
    ‖b‖≤(K^2/2)*(∫x,t x^2 ∂μ) ∧
    ‖k‖≤(K^2+K^3/6)*(sqrt (∫x,t x^2 ∂μ)*sqrt (∫x,t x^4 ∂μ)):=by
  intro b k
  have tir (j:ℕ):Integrable (fun x=>t x^j) μ:=(integrable_const (μ:=μ) (B^j)).mono' ((tm.pow_const j).aestronglyMeasurable) (by
    filter_upwards [tp,tb] with x hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _)]
    exact pow_le_pow_left₀ hx hy j)
  have iu(j:ℕ):Integrable (fun x=>U x^j) μ:=((tir j).const_mul (K^j)).mono' ((um.pow_const _).aestronglyMeasurable) (by
    filter_upwards [ub] with x hx
    rw [norm_pow,←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) hx j)
  have iv:Integrable V μ:=((tir 2).const_mul K).mono' vm.aestronglyMeasurable vb
  have i1: Integrable U μ:=by simpa using iu 1
  have uv:∀ᵐx ∂μ,‖U x*V x‖≤K^2*t x^3:=by
    filter_upwards [tp,ub,vb] with x hx u v;rw [norm_mul];exact (mul_le_mul u v (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have iuv:Integrable (fun x=>U x*V x) μ:=((tir 3).const_mul (K^2)).mono' (um.mul vm).aestronglyMeasurable uv
  have bd(I:ℕ)(d:ℂ)(dp:0<‖d‖):
      ‖∫x,U x^I/d ∂μ‖≤(K^I/‖d‖)*(∫x,t x^I ∂μ):=by
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le ((tir I).const_mul _)
    filter_upwards [ub] with x u;rw [norm_div,norm_pow]
    calc _ ≤(K*t x)^I/‖d‖:=by gcongr
         _ =_:=by rw [mul_pow];ring
  have be:=bd 2 (2:ℂ) (by norm_num);have ke:=bd 3 (6:ℂ) (by norm_num)
  norm_num only [Complex.norm_ofNat] at be ke
  have ux: ‖∫x,U x*V x ∂μ‖≤K^2*(∫x,t x^3 ∂μ):=by rw [←integral_const_mul];exact norm_integral_le_of_norm_le ((tir 3).const_mul _) uv
  constructor
  · dsimp [b];rw [integral_add iv ((iu 2).div_const _),cv,zero_add];exact be
  · dsimp [k]
    have sum:Integrable (fun x=>U x+U x*V x) μ:=i1.add iuv
    rw [integral_add sum ((iu 3).div_const _),integral_add i1 iuv,cu,zero_add]
    apply ((norm_add_le ..).trans (add_le_add ux ke)).trans
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_left (radial_interpolation μ t tm tp tb) (by positivity)

#print axioms centered_row_coefficients
end SelfNormalized.EmpiricalCube
