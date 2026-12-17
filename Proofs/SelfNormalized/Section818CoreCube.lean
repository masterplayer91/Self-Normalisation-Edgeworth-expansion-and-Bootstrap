import SelfNormalized.Section818CoreScale
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

def midThird (r lo:ℝ) (j:Fin p) (y:Vec p) := r*|cut lo (y j)|^3

theorem midCube [NeZero n] (P:ProbabilityMeasure (Vec p)) (data:dataClass P M κ K)
    (mn:0≤M) {D r lo:ℝ} (dp:0<D) (rp:0<r) (lp:0<lo) (j:Fin p)
    (rq:r≤uniformOrderConstant) (cap:r*lo^3≤n/D):
    (sample P n).real {x|midBar M≤|blockAverage univ (midThird r lo j) x|}≤2*exp (-3*D):=by
  let f:=midThird r lo j
  let μ:Measure (Vec p):=P
  have fn(y):0≤f y:=by unfold f midThird;positivity
  have fm:Measurable f:=measurable_const.mul
    ((((cut_measurable lo).comp (measurable_pi_apply j)).abs).pow_const 3)
  have fc(y):|f y|≤2*n/D:=by
    rw [abs_of_nonneg (fn y)]
    refine ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap lp.le (y j)) 3) rp.le).trans cap).trans ?_
    rw [mul_div_assoc]
    linarith only [show 0≤(n:ℝ)/D by positivity]
  have fi:Integrable f μ:=int_bdd μ fm fc
  have avg:(∫y,f y ∂μ)≤midPrice M:=by
    have pt(y):f y≤r*(1+(y j)^4):=by
      apply mul_le_mul_of_nonneg_left _ rp.le
      unfold cut
      split_ifs
      · by_cases h:|y j|≤1
        · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
        have z:=pow_le_pow_right₀ (le_of_not_ge h) (by decide:3≤4)
        rw [show |y j|^4=(y j)^4 by simpa using (Even.pow_abs (n:=4) (by decide) (y j))] at z
        exact z.trans (le_add_of_nonneg_left (by norm_num))
      · simp;positivity
    have iy:=(data.1 j).2.2.1
    apply (integral_mono fi (((integrable_const (1:ℝ)).add iy).const_mul r) pt).trans
    change (∫y,r*(1+(y j)^4) ∂(P:Measure (Vec p)))≤_
    rw [integral_const_mul,integral_add (integrable_const _) iy,integral_const,
      measureReal_univ_eq_one,one_smul]
    exact mul_le_mul rq (add_le_add le_rfl (data.1 j).2.2.2)
      (add_nonneg zero_le_one (integral_nonneg fun _=>by positivity)) (rp.le.trans rq)
  apply midDeviation dp P f fm fc
  · rw [abs_of_nonneg (integral_nonneg fn)];exact avg
  · have vi:Integrable (fun y=>f y^2) μ:=int_bdd μ (fm.pow_const _)
      (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (fc y) 2)
    have pt(y):f y^2≤(2*n/D)*f y:=by
      rw [sq];exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (fc y)) (fn y)
    apply (integral_mono vi (fi.const_mul (2*n/D)) pt).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left avg (by positivity)

end OrdinaryWildThreeHalves.EvenFit
