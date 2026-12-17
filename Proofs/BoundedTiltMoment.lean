import PairedCentralBand
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.EmpiricalCube

/-- One real exponential bound with only a second moment, needed to pay for
the n-fold fixed real tilt on truncated observations. -/
theorem exp_le_quadratic (u B:ℝ) (h:|u|≤B) :
    exp u≤1+u+(exp B+2)*u^2 :=by
  by_cases small:|u|≤1
  · have e:=abs_exp_sub_one_sub_id_le small
    have s:=le_abs_self (exp u-1-u)
    nlinarith [e,s,mul_nonneg (exp_pos B).le (sq_nonneg u),sq_nonneg u]
  · have big:1≤|u|:=le_of_not_ge small
    have vs:1≤u^2:=by nlinarith [sq_abs u,mul_self_le_mul_self (by norm_num :(0:ℝ)≤1) big]
    have vv:|u|≤u^2:=by nlinarith [sq_abs u,mul_nonneg (abs_nonneg u) (sub_nonneg.mpr big)]
    have e:=exp_le_exp.mpr ((le_abs_self u).trans h)
    nlinarith [e,mul_nonneg (exp_pos B).le (sub_nonneg.mpr vs),neg_le_abs u]

theorem nfold_normalizer {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(fm:Measurable f)(n:ℕ){H M:ℝ}(fb:∀ᵐx ∂μ,|f x|≤H)
    (center:∫x,f x ∂μ=0)(mom:(n:ℝ)*(∫x,f x^2 ∂μ)≤M):
    (∫x,exp (f x) ∂μ)^n≤exp ((exp H+2)*M):=by
  have i:Integrable f μ:=(integrable_const (μ:=μ) H).mono' fm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using fb)
  have j:Integrable (fun x=>f x^2) μ:=(integrable_const (μ:=μ) (H^2)).mono' (fm.pow_const 2).aestronglyMeasurable
    (by filter_upwards [fb] with x hx;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (f x)];exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have e:Integrable (fun x=>exp (f x)) μ:=(integrable_const (μ:=μ) (exp H)).mono' fm.exp.aestronglyMeasurable
    (by filter_upwards [fb] with x hx;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans hx))
  have ci:Integrable (fun x=>1+f x) μ:=(integrable_const (μ:=μ) (1:ℝ)).add i
  have b:=integral_mono_ae e (ci.add (j.const_mul (exp H+2))) (show ∀ᵐx ∂μ,exp (f x)≤(1+f x)+(exp H+2)*f x^2 by
    filter_upwards [fb] with x hx;exact exp_le_quadratic _ _ hx)
  simp only [Pi.add_apply] at b
  rw [integral_add ci (j.const_mul _),integral_add (integrable_const _) i,integral_const_mul,center] at b
  simp only [integral_const,measureReal_univ_eq_one,one_smul,add_zero] at b
  have expb:=b.trans ((add_comm ..).le.trans (add_one_le_exp _))
  apply (pow_le_pow_left₀ (integral_nonneg fun _=>(exp_pos _).le) expb n).trans
  rw [←exp_nat_mul];apply exp_le_exp.mpr
  simpa only [mul_left_comm (n:ℝ)] using mul_le_mul_of_nonneg_left mom (by positivity :(0:ℝ)≤exp H+2)
#print axioms nfold_normalizer
end SelfNormalized.EmpiricalCube
