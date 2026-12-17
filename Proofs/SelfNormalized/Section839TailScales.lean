import SelfNormalized.Section839TailThreshold
import SelfNormalized.Section839TailScalar
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

def denominatorRate (M:ℝ):=256*(4*(1+M))^2
def numeratorRate (M:ℝ):=8*canonicalConstant*(1+M)
def exponentCost (M η:ℝ):= numeratorRate M * (2*(1+Response.factor η)^3) + (2+2*Response.factor η)
def tailCost (M U η:ℝ):=
    4*exp (denominatorRate M/2) +
    4*(1+exp 1)*exp (exponentCost M η)*(3*(1+Response.factor η)*Response.densityCost U η)

theorem denominator_pos (mn:0≤M):0<denominatorRate M:=by unfold denominatorRate;positivity
theorem numerator_pos (mn:0≤M):0<numeratorRate M:=by unfold numeratorRate canonicalConstant;positivity

theorem surviving_card [NeZero n] [NeZero p] (hn:2≤n) (small:logSize n p^3/n≤1):
    logSize n p^3 ≤ 2*((n-1:ℕ):ℝ) := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have two:(n:ℝ)≤2*((n-1:ℕ):ℝ):=by
    exact_mod_cast (show n≤2*(n-1) by omega)
  exact ((div_le_one np).mp small).trans two

/-- The exponentially small lower-denominator event can be summed over
all p at a bounded cost, even if M is a large class constant. -/
theorem survivor_exp [NeZero p] [NeZero n] (hn:2≤n) (small:logSize n p^3/n≤1)
    (ap:0<a):
    (p:ℝ)*exp (-((n-1:ℕ):ℝ)/a)≤exp (a/2):=by
  have z:=surviving_card hn small
  have d:=logSize_ge_one n p
  have pd:log (p:ℝ)≤logSize n p:=by unfold logSize;linarith only [Real.log_natCast_nonneg n]
  have dd:= (pow_le_pow_right₀ d (by decide:2≤3)).trans z
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  conv_lhs=>lhs;rw [←exp_log pp]
  rw [←exp_add,exp_le_exp,neg_div,← sub_eq_add_neg]
  have le : log p- a/2 ≤ ((n-1:ℕ):ℝ)/a:=(le_div_iff₀ ap).mpr (by
    linarith only [dd,mul_le_mul_of_nonneg_right pd ap.le,sq_nonneg (logSize n p-a)])
  linarith only [le]

theorem root_ratio [NeZero p] [NeZero n] (hn:2≤n) (small:logSize n p^3/n≤1) :
    (√(logSize n p))^3≤2*√(((n-1:ℕ):ℝ)):=by
  have z:=surviving_card hn small
  apply le_of_sq_le_sq _ (by positivity)
  rw [←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt (zero_le_one.trans (logSize_ge_one _ _)),
      mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  linarith only [z,Nat.cast_nonneg (α:=ℝ) (n-1)]

theorem survivor_cubic [NeZero p] [NeZero n] (hn:2≤n) (small:logSize n p^3/n≤1)
    (mn:0≤M) (tn:0≤t) (bound:t+1≤(1+Response.factor η)*√(logSize n p)) :
    numeratorRate M*(t+1)^3/√(((n-1:ℕ):ℝ)) ≤
      numeratorRate M*(2*(1+Response.factor η)^3) := by
  have mp:0<((n-1:ℕ):ℝ):=by exact_mod_cast (show 0<n-1 by omega)
  have f:=zero_le_one.trans (Response.fac_one η)
  have u:=pow_le_pow_left₀ (by positivity) bound 3
  rw [mul_pow] at u
  have a:=u.trans (mul_le_mul_of_nonneg_left (root_ratio hn small) (by positivity))
  rw [div_le_iff₀ (sqrt_pos.mpr mp)]
  exact (mul_le_mul_of_nonneg_left a (numerator_pos mn).le).trans_eq (by ring)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
