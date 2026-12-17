import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000
variable {Q:ℝ}

/-- The one-dimensional factor costs a single logarithm. -/
theorem log_segment (qn:0≤Q):
    (∫x:ℝ in Icc (-Q) Q,1/(1+|x|))=2*log (1+Q):=by
  let f:=fun x:ℝ=>1/(1+|x|)
  have cf:Continuous f:=continuous_const.div
    (continuous_const.add continuous_id.abs) (fun x=>by positivity)
  have right:(∫x in (0:ℝ)..Q,f x)=log (1+Q):=by
    have eq:(∫x in (0:ℝ)..Q,f x)=∫x in (0:ℝ)..Q,1/(1+x):=by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le qn] at hx
      simp [f,abs_of_nonneg hx.1]
    rw [eq,intervalIntegral.integral_comp_add_left (fun x:ℝ=>1/x),
      add_zero,integral_one_div_of_pos (by norm_num) (by positivity),div_one]
  have left:(∫x in (-Q)..0,f x)=log (1+Q):=by
    have e:=intervalIntegral.integral_comp_neg (a:=0) (b:=Q) f
    rw [neg_zero] at e
    rw [←e,←right]
    simp [f]
  change (∫x in Icc (-Q) Q,f x)=_
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (neg_le_self qn),
    ←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (-Q) 0)
      (cf.intervalIntegrable 0 Q),left,right,two_mul]

theorem log_factorial (d:ℕ) (qn:0≤Q):
    (2*log (1+Q))^d≤(Nat.factorial d:ℝ)*(1+Q)^2:=by
  have ln:0≤log (1+Q):=log_nonneg (le_add_of_nonneg_right qn)
  have h:=Real.pow_div_factorial_le_exp _ (by positivity:0≤2*log (1+Q)) d
  have e:exp (2*log (1+Q))=(1+Q)^2:=by
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),sq]
  rw [e] at h
  exact (div_le_iff₀ (by positivity:0<(Nat.factorial d:ℝ))).mp h |>.trans_eq (mul_comm ..)

end SelfNormalized.TwoRunBounds.Pop
end
