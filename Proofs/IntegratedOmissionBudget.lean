import FiniteFittedResponse
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube

theorem sixth_row_radius {p:ℕ}(R:Entries p)(x w:Vec p):
    (rowRadius R x w)^6 ≤ 1024*(1+‖R‖^6+‖x‖^6+‖w‖^6):=by
  have h:=add_pow_le (show 0≤1+‖R‖ by positivity) (add_nonneg (norm_nonneg x) (norm_nonneg w)) 6
  have h₁:=add_pow_le (show (0:ℝ)≤1 by norm_num) (norm_nonneg R) 6
  have h₂:=add_pow_le (norm_nonneg x) (norm_nonneg w) 6
  unfold rowRadius;rw [add_assoc (1+‖R‖)]
  norm_num at h h₁ h₂
  linarith only [h,h₁,h₂]

/-- Both retained row terms consume just one sixth moment: the two different
rows have cubic rather than sixth degree apiece. The auxiliary reference rows
may have any coupling with the original population. -/
theorem integrated_omission_bound {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (r:Ω→ℝ)(r1:∀x,1≤r x)(m:Integrable (fun x=>r x^6) μ)
    (d4:Ω→ℝ)(d33:Ω×Ω→ℝ){B z t:ℝ}(bp:0≤B)(zp:0≤z)(tp:0≤t)(tz:t≤z)
    (h₄:∀x,|d4 x|≤B*z*r x^4)
    (h₃:∀xy,|d33 xy|≤B*z*r xy.1^3*r xy.2^3):
    |z*(∫x,d4 x ∂μ)+t*(∫xy,d33 xy ∂μ.prod μ)|≤3*B*z^2*(∫x,r x^6 ∂μ):=by
  let K:=∫x,r x^6 ∂μ
  have kn:0≤K:=integral_nonneg (fun _=>by positivity)
  have v:‖∫x,d4 x ∂μ‖≤∫x,(B*z)*(r x^6) ∂μ:=
    norm_integral_le_of_norm_le (m.const_mul _) (ae_of_all μ (fun x=>(h₄ x).trans
       (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (r1 x) (by decide:4≤6)) (mul_nonneg bp zp))))
  have i₁:Integrable (fun xy:Ω×Ω=>r xy.1^6) (μ.prod μ):=by
    simpa only [Pi.one_apply,mul_one] using m.mul_prod (integrable_const (μ:=μ) (1:ℝ))
  have i₂:Integrable (fun xy:Ω×Ω=>r xy.2^6) (μ.prod μ):=by
    simpa only [Pi.one_apply,one_mul] using (integrable_const (μ:=μ) (1:ℝ)).mul_prod m
  have w:‖∫xy,d33 xy ∂μ.prod μ‖≤∫xy,(B*z)*(r xy.1^6+r xy.2^6) ∂μ.prod μ:=by
    apply norm_integral_le_of_norm_le ((i₁.add i₂).const_mul _)
    filter_upwards with xy
    apply (h₃ xy).trans
    rw [mul_assoc (B*z)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg bp zp)
    change r xy.1^3*r xy.2^3≤r xy.1^6+r xy.2^6
    have h:=two_mul_le_add_sq (r xy.1^3) (r xy.2^3)
    rw [←pow_mul,←pow_mul] at h
    calc
      r xy.1^3*r xy.2^3 ≤ 2*(r xy.1^3*r xy.2^3):=le_mul_of_one_le_left
        (mul_nonneg (pow_nonneg (zero_le_one.trans (r1 xy.1)) 3) (pow_nonneg (zero_le_one.trans (r1 xy.2)) 3)) (by norm_num)
      _ ≤ r xy.1^6+r xy.2^6:=by simpa only [←mul_assoc,show (3:ℕ)*2=6 by decide] using h
  rw [integral_const_mul] at v
  rw [integral_const_mul,integral_add i₁ i₂,integral_fun_fst (fun x=>r x^6),integral_fun_snd (fun x=>r x^6)] at w
  simp only [measureReal_univ_eq_one,one_smul] at w
  change |∫x,d4 x ∂μ|≤B*z*K at v
  change |∫xy,d33 xy ∂μ.prod μ|≤B*z*(K+K) at w
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg zp,abs_of_nonneg tp]
  have w₂:=mul_le_mul tz w (abs_nonneg _) (show 0≤z by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left v zp,w₂]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.integrated_omission_bound
