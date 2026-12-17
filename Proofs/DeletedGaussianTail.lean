import GrowingMarkResponse
import MultipleMarkBound

noncomputable section
namespace SelfNormalized.DeletedGaussianTail
open Real Set MeasureTheory ProbabilityTheory Filter CriticalProducts ScalarEdgeworth PositiveScalar
open scoped Topology BigOperators
abbrev Q (x:ℝ) := survival (gaussianReal 0 1) x

/-- The Gaussian hazard is at most 2x for x≥1. Integrating in the square of
the threshold bounds the cost of deleting any number of observations. -/
theorem tail_shift {x y:ℝ} (y1:1≤y) (yx:y≤x) :
    Q y ≤ exp (x^2-y^2)*Q x := by
  let f:=fun t:ℝ=>exp (t^2)*Q t
  have df(t:ℝ):HasDerivAt f (exp (t^2)*(2*t*Q t-density t)) t:=by
    have u : HasDerivAt Q (-density t) t := by
      simpa [Q,survival,gaussianCdf] using (cdf_derivative t).const_sub 1
    convert (((hasDerivAt_id t).pow 2).exp.mul u) using 1 <;> simp <;> ring
  have mono : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ)) (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have t1:1<t:=ht
    have tq:=gaussian_survival_pos t
    have h:=GaussianTailMoment.mills_lower t
    change t*density t ≤ (1+t^2)*Q t at h
    have yy:1≤t^2:=by nlinarith [sq_nonneg (t-1)]
    have htQ : 0≤Q t:=tq.le
    have h1 : t*density t ≤ t*(2*t*Q t):=by
      nlinarith [mul_nonneg (sub_nonneg.mpr yy) htQ]
    rw [(df t).deriv];exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr
      ((mul_le_mul_iff_of_pos_left (by linarith : 0<t)).mp h1))
  have h:=mono y1 (y1.trans yx) yx
  change exp (y^2)*Q y ≤ exp (x^2)*Q x at h
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  linarith

/-- Uniform bound on the actual Gaussian remainder after k deletions. -/
theorem retained {m:ℕ} {x k:ℝ} (x1:1≤x) (k0:0≤k) (hk:1≤x^2-k)
    (m6:6≤(m:ℝ)) (m16:16*shapeConstant≤(m:ℝ))
    (budget:200*shapeConstant*(1+x^4)≤(m:ℝ)) :
    1-rawCdf m (sqrt (x^2-k)) ≤ 2*exp k*Q x := by
  let t:=sqrt (x^2-k)
  have tp:0≤t:=sqrt_nonneg _
  have t2:t^2=x^2-k:=sq_sqrt (by linarith)
  have ty:1≤t:=by nlinarith
  have tx:t≤x:=by nlinarith
  have t4:t^4≤x^4:=pow_le_pow_left₀ tp tx _
  have fac:0≤200*shapeConstant:=by unfold shapeConstant;positivity
  have bound:=gaussian_selfroot_relative (n:=m) m6 m16 t
  have mpos:0<(m:ℝ):=by linarith
  have bd : 200*shapeConstant/(m:ℝ)*(1+t^4)≤1 := by
    rw [div_mul_eq_mul_div,div_le_one mpos]
    exact (mul_le_mul_of_nonneg_left (by linarith) fac).trans budget
  have qo:0≤Q t:=(gaussian_survival_pos t).le
  have err : |rawCdf m t-gaussianCdf t| ≤ Q t := by
    apply bound.trans
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (min_le_right (gaussianCdf t) (1-gaussianCdf t)) (by positivity)) (div_nonneg fac mpos.le))
    rw [←mul_assoc]; exact mul_le_of_le_one_left qo bd
  have ratio:=tail_shift ty tx
  rw [show x^2-t^2=k by linarith] at ratio
  change 1-rawCdf m t ≤ _
  change Q t≤exp k*Q x at ratio
  have qdef:Q t=1-gaussianCdf t:=rfl
  linarith [neg_le_abs (rawCdf m t-gaussianCdf t)]

theorem many_deletions {x k:ℝ} (x1:1≤x) (large:x^2-1≤k) :
    1 ≤ (Q 1)⁻¹*exp k*Q x := by
  have h:=tail_shift (y:=1) le_rfl x1
  simp only [one_pow] at h
  have b:=h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr large) (gaussian_survival_pos x).le)
  have hp:=gaussian_survival_pos 1
  calc 1 = (Q 1)⁻¹ * Q 1 := (inv_mul_cancel₀ hp.ne').symm
       _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left b (inv_nonneg.mpr hp.le)
end SelfNormalized.DeletedGaussianTail
#print axioms SelfNormalized.DeletedGaussianTail.retained
#print axioms SelfNormalized.DeletedGaussianTail.many_deletions
