import SelfNormalized.Section825RunDiff
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u v w : ℝ} {x y : ℂ}

def rowDiff (ν:ProbabilityMeasure ℝ) (s t:ℝ):ℂ :=
  phi (ν:Measure ℝ) (quadPhase s t) - (exp (-s^2/2):ℂ)

def oddSymbol (s t:ℝ):ℂ := -(s:ℂ)*t-Complex.I*(s:ℂ)^3/6
def evenSymbol (r s t:ℝ):ℂ :=
  -((r:ℂ)-1)*(t:ℂ)^2/2 - Complex.I*((r:ℂ)-1)*(s:ℂ)^2*t/2 + ((r:ℂ)-3)*(s:ℂ)^4/24

/-- Uniform exponential Taylor bound on the closed left half-plane. -/
theorem dissipative_remainder (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1)
    (hp:1≤n) (hu:n≤6):
    ‖Complex.exp x - ∑ m ∈ Finset.range n, x^m/(m.factorial:ℂ)‖ ≤ 8*v^n:=by
  have vp:0≤v:=(norm_nonneg _).trans hx
  by_cases small:v≤1
  · refine (Complex.exp_bound (hx.trans small) hp).trans ?_
    rw [mul_comm (8:ℝ)]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx n) ?_ (by positivity) (by positivity)
    interval_cases n <;> norm_num [Nat.factorial]
  have big:1≤v:=le_of_not_ge small
  refine (norm_sub_le ..).trans ((add_le_add he (norm_sum_le ..)).trans ?_)
  have bound(m:ℕ)(hm:m∈Finset.range n):‖x^m/(m.factorial:ℂ)‖ ≤ v^n:=by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    have j:1≤(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
    refine (div_le_self (by positivity) j).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) hx m).trans
      (pow_le_pow_right₀ big (Finset.mem_range.mp hm).le)
  refine (add_le_add le_rfl (Finset.sum_le_sum bound)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have c:(n:ℝ)≤6:=by exact_mod_cast hu
  nlinarith only [one_le_pow₀ big (n:=n),mul_le_mul_of_nonneg_right c (pow_nonneg vp n)]

namespace Scaled
theorem rem1 (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1):
    ‖Complex.exp x-(1)‖ ≤ 8*v^1:=by
  have h:=dissipative_remainder (n:=1) hx he (by omega) (by omega)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h

theorem rem2 (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1):
    ‖Complex.exp x-(1+x)‖ ≤ 8*v^2:=by
  have h:=dissipative_remainder (n:=2) hx he (by omega) (by omega)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h

theorem rem3 (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1):
    ‖Complex.exp x-(1+x+x^2/2)‖ ≤ 8*v^3:=by
  have h:=dissipative_remainder (n:=3) hx he (by omega) (by omega)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h

theorem rem5 (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1):
    ‖Complex.exp x-(1+x+x^2/2+x^3/6+x^4/24)‖ ≤ 8*v^5:=by
  have h:=dissipative_remainder (n:=5) hx he (by omega) (by omega)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h

theorem rem6 (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1):
    ‖Complex.exp x-(1+x+x^2/2+x^3/6+x^4/24+x^5/120)‖ ≤ 8*v^6:=by
  have h:=dissipative_remainder (n:=6) hx he (by omega) (by omega)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h
end Scaled
#print axioms dissipative_remainder

end SelfNormalized.TwoRunBounds
end
