import SelfNormalized.Section819CubicNorm

/-! Summable noise bound with the full cubic price. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811

theorem large_noise_slack [NeZero n] [NeZero p] {a m N : ℝ}
    (kp : 0 < κ) (hm : 20 ≤ m) (nn : 0 ≤ N) (ub : N ≤ cubicBase κ * ((2*n*p:ℕ):ℝ)^6)
    (k1 : 1 ≤ k) (ku : k ≤ p) :
    fitNoise k a N (m*k*logSize n p) ≤ (cubicBase κ * fitNoiseConst a κ) * rate n p^2 *
      ((exp (logSize n p))^k)⁻¹ := by
  let D := logSize n p
  let q:=(2*n*p)^2
  have hg:p≤q:=by
    unfold q
    have hx : p ≤ 2*n*p := Nat.le_mul_of_pos_left _ (by have:=NeZero.pos n;omega)
    exact hx.trans (Nat.le_self_pow (by decide) _)
  have qp:0<q:=(NeZero.pos p).trans_le hg
  letI:NeZero q:=⟨qp.ne'⟩
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dn : 0 ≤ D := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have qn : 0 < (q:ℝ) := by exact_mod_cast qp
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have kD : D ≤ k*D := le_mul_of_one_le_left dn k1'
  have lq : log q ≤ 2*D := by
    unfold D q logSize
    push_cast
    rw [Real.log_pow,log_mul (by positivity) pp.ne',log_mul (by norm_num) np.ne']
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  have ln : log n ≤ D := by unfold D logSize;linarith [Real.log_natCast_nonneg p]
  have u : (q:ℝ)^4*exp (-(m*k*D)/2) ≤ 1/(n:ℝ)*(exp D ^ k)⁻¹ := by
    rw [show (q:ℝ)^4 = exp (4*log q) by
          simpa [exp_log qn] using (Real.exp_nat_mul (log q) 4).symm,
        show 1/(n:ℝ) = exp (-log n) by rw [exp_neg,exp_log np,one_div],
        ←Real.exp_nat_mul,←exp_neg,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ)*D by positivity),kD,lq,ln,dn]
  have b : 1/(n:ℝ) ≤ rate n p^2 := by
    rw [rate_squared]
    exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  have c1 := cubicBase_one κ
  have c0 := zero_lt_one.trans_le c1
  have zn:0 ≤ m*k*logSize n p := by
    change 0 ≤ m*k*D
    have : 0 ≤ m := by linarith only [hm]
    positivity
  have base : 1 ≤ fitNormBase κ := by
    unfold fitNormBase
    exact Real.one_le_sqrt.mpr (by linarith only [show 0≤4*((1/κ)^2*fitH^2+(1/κ)*fitH^2) by positivity])
  have cap : N/cubicBase κ ≤ fitNormBase κ * (q:ℝ)^3 := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) base)
    rw [div_le_iff₀ c0]
    unfold q
    refine ub.trans_eq ?_
    push_cast; ring
  have r := fit_noise_price (p:=q) a κ zn (div_nonneg nn c0.le) cap k1 (ku.trans hg)
  have step : fitNoise k a N (m*k*logSize n p) ≤
      cubicBase κ * fitNoise k a (N/cubicBase κ) (m*k*logSize n p) := by
    unfold fitNoise
    rw [mul_add (cubicBase κ),←mul_assoc (cubicBase κ) (N/cubicBase κ),
      mul_div_cancel₀ N c0.ne']
    refine add_le_add_right (le_mul_of_one_le_left ?_ c1) _
    positivity
  rw [mul_assoc (cubicBase κ),mul_assoc (cubicBase κ)]
  refine step.trans (mul_le_mul_of_nonneg_left (r.trans ?_) c0.le)
  rw [mul_assoc (fitNoiseConst a κ)]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right b (by positivity)))
    (fit_noise_const_nn ..)


end OrdinaryWildThreeHalves.EvenFit.One
end
