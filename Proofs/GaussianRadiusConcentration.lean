import DeletedGaussianTail

noncomputable section
namespace SelfNormalized.GaussianRadiusConcentration
open Real ProbabilityTheory MeasureTheory Finset PositiveScalar Student

/-- Exact square mgf at the Chernoff optimizer for a threshold c times
the number of Gaussian observations. -/
theorem scalar {c:ℝ} (hc:0<c) :
    ∫x:ℝ,exp (((1-c⁻¹)/2)*x^2) ∂gaussianReal 0 1 = sqrt c := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  change (∫x:ℝ,gaussianPDFReal 0 1 x*exp (((1-c⁻¹)/2)*x^2))=_
  have fact (x:ℝ) : gaussianPDFReal 0 1 x*exp (((1-c⁻¹)/2)*x^2)=
      (sqrt (2*π))⁻¹*exp (-(1/(2*c))*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,←exp_add]
    congr 2;field_simp;ring
  simp_rw [fact]
  rw [integral_const_mul,integral_gaussian]
  have eq:π/(1/(2*c))=2*π*c:=by field_simp;ring
  rw [eq,sqrt_mul (show 0≤2*π by positivity) c,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem mgf_radius (n:ℕ) {c:ℝ} (hc:0<c) :
    mgf (@sumsq n) (iidNormal n) ((1-c⁻¹)/2) = (sqrt c)^n := by
  letI : MeasureSpace ℝ := ⟨gaussianReal 0 1⟩
  letI : IsProbabilityMeasure (volume:Measure ℝ):=inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  let t:=(1-c⁻¹)/2
  have h:(∫z:Fin n→ℝ, ∏j,exp (t*(z j)^2) ∂iidNormal n)=
     ∏_j:Fin n,(∫x:ℝ,exp (t*x^2) ∂gaussianReal 0 1):=
        integral_fintype_prod_eq_prod (Fin n) (fun _ x=>exp (t*x^2))
  simp_rw [←Real.exp_sum,←Finset.mul_sum] at h
  simpa [mgf,sumsq,t,scalar hc] using h

def rate (c:ℝ):=(c-1-log c)/2

theorem rate_pos {c:ℝ} (hc:0<c) (h1:c≠1):0<rate c:=by
  unfold rate;linarith [log_lt_sub_one_of_pos hc h1]

theorem radius_bound (n:ℕ) {c:ℝ} (hc:0<c) :
    (iidNormal n).real {z|if 1≤c then c*(n:ℝ)≤sumsq z else sumsq z≤c*n}
       ≤exp (-(n:ℝ)*rate c) := by
  let t:=(1-c⁻¹)/2
  have m:=mgf_radius n hc
  have integ:Integrable (fun z:Fin n→ℝ=>exp (t*sumsq z)) (iidNormal n):=by
    by_contra hh
    have az:=integral_undef hh
    change (∫z,exp (t*sumsq z) ∂iidNormal n)=_ at m
    rw [az] at m
    exact (pow_pos (sqrt_pos.mpr hc) n).ne' m.symm
  have endval:exp (-t*(c*n))*mgf (@sumsq n) (iidNormal n) t = exp (-(n:ℝ)*rate c):=by
    rw [m,←exp_log (sqrt_pos.mpr hc),←exp_nat_mul,log_sqrt hc.le,←exp_add]
    congr 1;dsimp [t,rate];field_simp;ring
  rw [←endval]
  by_cases h:1≤c
  · simp only [if_pos h]
    apply measure_ge_le_exp_mul_mgf _ _ integ
    dsimp [t];have hi:c⁻¹≤1:=(inv_le_one₀ hc).mpr h
    linarith
  · simp only [if_neg h]
    apply measure_le_le_exp_mul_mgf _ _ integ
    dsimp [t];have hi:1≤c⁻¹:=(one_le_inv₀ hc).mpr (le_of_not_ge h)
    linarith
end SelfNormalized.GaussianRadiusConcentration
#print axioms SelfNormalized.GaussianRadiusConcentration.radius_bound
