import SmoothRankIncrement
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeTensorMoments

/-- Differentiation of a single row parameter times a smooth multiplier. -/
theorem times_x_rule (k:ℕ){f:ℝ→ℝ}(sf:ContDiff ℝ (k+1:ℕ) f)(x:ℝ):
    iteratedDeriv (k+1) (fun t=>t*f t) x=x*iteratedDeriv (k+1) f x + ((k+1:ℕ):ℝ)*iteratedDeriv k f x:=by
  induction k generalizing x with
  | zero =>
    have df:=sf.differentiable (by norm_num) x
    simpa [add_comm] using (hasDerivAt_id x).mul df.hasDerivAt |>.deriv
  | succ k ih =>
    have l:ContDiff ℝ (k+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.le_succ (k+1))
    have eq:(iteratedDeriv (k+1) (fun t=>t*f t))=fun t=>t*iteratedDeriv (k+1) f t + ((k+1:ℕ):ℝ)*iteratedDeriv k f t:=funext (ih l)
    have d1:=sf.differentiable_iteratedDeriv (k+1) (by exact_mod_cast Nat.lt_succ_self (k+1)) x
    have d0:=sf.differentiable_iteratedDeriv k (by exact_mod_cast (by omega:k<k+1+1)) x
    have q:=((hasDerivAt_id x).mul d1.hasDerivAt).add (d0.hasDerivAt.const_mul ((k+1:ℕ):ℝ))
    simp only [id_eq] at q
    rw [iteratedDeriv_succ,eq,q.deriv]
    rw [←iteratedDeriv_succ,←iteratedDeriv_succ]
    push_cast;ring

/-- All lower derivatives at zero of t^m f(t) vanish, and its mth
Taylor coefficient is exactly f(0). This requires only k derivatives. -/
theorem physical_shift (k m:ℕ){f:ℝ→ℝ}(sf:ContDiff ℝ k f)(le:k≤m):
    iteratedDeriv k (fun t=>t^m*f t) 0=if k=m then (k.factorial:ℝ)*f 0 else 0:=by
  induction k generalizing m with
  | zero =>
    simp only [iteratedDeriv_zero]
    cases m <;> simp
  | succ k ih =>
    cases m with
    | zero =>omega
    | succ m =>
      have st:ContDiff ℝ (k+1:ℕ) (fun t=>t^m*f t):=(contDiff_id.pow m).mul sf
      have eq:(fun t:ℝ=>t^(m+1)*f t)=(fun t=>t*(t^m*f t)):=by funext t;ring
      rw [eq,times_x_rule k st 0,zero_mul,zero_add,ih m (sf.of_le (by exact_mod_cast Nat.le_succ k)) (by omega)]
      by_cases h:k=m
      · simp [h,Nat.factorial_succ];ring
      · simp [h]
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.physical_shift
