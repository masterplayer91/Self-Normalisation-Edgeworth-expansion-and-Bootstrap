import SelfNormalized.Section820TailFeature

/-! All-column lower bound on the quadratic Gram form of the centered
refit under the actual joint law of observations and multipliers. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

def tailGramCost (K:ℝ):ℝ := 3*16*(K^4)^2/(1/16:ℝ)^2

theorem tail_gram_rate [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (ν:ProbabilityMeasure ℝ) (ko:1≤K) :
    (sample (tailPair P ν) n).real (tailBad P ν K n) ≤
      (18+tailGramCost K^2)*(logSize n p^3/n)^2:=by
  let D:=logSize n p
  let G:=tailGramCost K
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have kp:=zero_lt_one.trans_le ko
  have gp:0<G:=by unfold G tailGramCost; positivity
  have d1:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le d1
  by_cases h:G*D ≤ n
  · have small: -(n:ℝ)*(1/16:ℝ)^2/(16*(K^4)^2)≤ -3*D:=by
      rw [div_le_iff₀ (by positivity)]
      unfold G tailGramCost at h
      rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)] at h
      linarith only [h]
    have eq:(p:ℝ)*exp (-3*D)*(n:ℝ)^2=exp (log p+log n+log n-3*D):=by
      rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log pp,Real.exp_log np,neg_mul,Real.exp_neg]
      ring
    have z:log (p:ℝ)+log n+log n-3*D ≤ 0:=by
      unfold D logSize;linarith only [Real.log_natCast_nonneg n,Real.log_natCast_nonneg p]
    have t:(p:ℝ)*exp (-3*D)≤1/(n:ℝ)^2:=
      (le_div_iff₀ (by positivity)).mpr (eq.le.trans (exp_le_one_iff.mpr z))
    have one:1/(n:ℝ)^2 ≤ (D^3/n)^2:=by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_pow₀ d1)) (sq_nonneg _)
    refine (tailBad_prob P ν ko).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) pp.le).trans (t.trans one))
      (by positivity) (by positivity)
  · refine measureReal_le_one.trans ?_
    have e : 1≤G*(D^3/n):=by
      rw [←mul_div_assoc,le_div_iff₀ np,one_mul]
      exact (le_of_not_ge h).trans (mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ d1 (show 1≤3 by decide)) gp.le)
    refine (one_le_pow₀ (n:=2) e).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)


end OrdinaryWildThreeHalves.EvenFit.One
end
