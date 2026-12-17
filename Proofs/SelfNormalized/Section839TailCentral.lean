import SelfNormalized.Section839TailPrice
import SelfNormalized.Section839TailRelabel
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

variable [NeZero p] [NeZero n]

/-- This class constant is independent of the sample size and dimension. -/
def tailBudget (M U η:ℝ):=|tailCost M U η|+|Response.lowCount U η|+1

theorem tailBudget_ge_one (M U η:ℝ):1≤tailBudget M U η:=
  le_add_of_nonneg_left (by positivity)

theorem tailSum_dimension (P:ProbabilityMeasure (Vec p)) (s:ℝ)
    (hx:∀j:Fin p,∀i:Fin n,
      residualTail P (fun x=>x j) {i} ((s-margin p s)^2-1) ≤ a)
    (ha:(p:ℝ)*a ≤ b*logSize n p):
    tailSum P n s / ((n:ℝ)*logSize n p) ≤ b:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  apply (div_le_iff₀ (mul_pos np dp)).mpr
  unfold tailSum
  refine (sum_le_sum fun j _=>sum_le_sum fun i _=>hx j i).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left ha np.le]

theorem tailSum_count (P:ProbabilityMeasure (Vec p)) (s:ℝ) (n:ℕ) [NeZero n]
    (ha:(p:ℝ) ≤ b):
    tailSum P n s / ((n:ℝ)*logSize n p) ≤ b:=by
  refine tailSum_dimension P s (a:=1) (fun j i=>?_) ?_
  · rw [residualTail_eq]
    exact measureReal_le_one
  · rw [mul_one]
    exact ha.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans ha) (logSize_ge_one _ _))

theorem one_row_dimension (hn:n<2) (small:logSize n p^3/n≤1) : (p:ℝ)≤1:=by
  have np:=NeZero.pos n
  have ne:n=1:=by omega
  subst n
  rw [Nat.cast_one,div_one] at small
  have z:= (pow_le_pow_right₀ (logSize_ge_one 1 p) (by decide:1≤3)).trans small
  rw [pow_one] at z
  unfold logSize at z
  rw [Nat.cast_one,log_one] at z
  have dl:log p≤0:=by linarith only [z]
  have f:=exp_le_exp.mpr dl
  rw [exp_log (by exact_mod_cast NeZero.pos p:0<(p:ℝ)),exp_zero] at f
  exact f

/-- Uniform bound for discarded-coordinate leave-one-out probabilities.
Only the existing central calibration and fourth moment are used. -/
theorem tailSum_bound (h:Response.Central P F M κ U η (Response.height η p) s)
    (mn:0≤M) (small:logSize n p^3/n≤1):
    tailSum P n s / ((n:ℝ)*logSize n p) ≤ tailBudget M U η:=by
  by_cases hn:2≤n
  · rcases le_total s 3 with hs|hs
    · apply tailSum_count
      unfold tailBudget
      linarith only [h.low_count hs,le_abs_self (Response.lowCount U η),abs_nonneg (tailCost M U η)]
    · apply tailSum_dimension P s (fun j i=>deleted_price h.law hn hs i j)
      refine (central_price h mn hn small hs).trans (mul_le_mul_of_nonneg_right ?_
        (zero_le_one.trans (logSize_ge_one _ _)))
      unfold tailBudget
      linarith only [le_abs_self (tailCost M U η),abs_nonneg (Response.lowCount U η)]
  · exact tailSum_count P s n ((one_row_dimension (lt_of_not_ge hn) small).trans
      (tailBudget_ge_one ..))

#print axioms tailSum_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
