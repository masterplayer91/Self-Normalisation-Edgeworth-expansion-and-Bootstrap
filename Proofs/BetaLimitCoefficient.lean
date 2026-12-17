import PaperVerified
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace SelfNormalized.BetaLimitCoefficient
open Real Polynomial Set

/-- Polynomials produced by successive differentiations of the limiting maximum cdf. -/
def P : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => X * (P n + (P n).derivative)

private theorem low_coeff (n : ℕ) : (P (n+1)).coeff 0 = 0 ∧ (P (n+1)).coeff 1 = 1 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    constructor
    · simp [P]
    · rw [P,show 1=0+1 by rfl,coeff_X_mul,coeff_add,coeff_derivative]
      simpa [ih.1,ih.2]

theorem derivative_identity (s : ℕ) (k L : ℝ) :
    iteratedDeriv s (fun z => exp (-L*exp (k*z))) =
      fun z => k^s * exp (-L*exp (k*z)) * (P s).eval (-L*exp (k*z)) := by
  induction s with
  | zero => simp [P]
  | succ s ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    let y := fun z : ℝ => -L * exp (k*z)
    have h : HasDerivAt y (-L*(exp (k*z)*k)) z := by
      simpa [y] using (((hasDerivAt_id z).const_mul k).exp.const_mul (-L))
    have H := (((Real.hasDerivAt_exp _).comp z h).const_mul (k^s)).mul
      (((P s).hasDerivAt (y z)).comp z h)
    change deriv (fun z => k^s*exp (y z)*(P s).eval (y z)) z = _
    simp only [Function.comp_def] at H
    rw [H.deriv,P,eval_mul,eval_X,eval_add,pow_succ]
    dsimp [y];ring

/-- At every positive order, arbitrarily small fixed intensities give a
nonzero omitted Taylor coefficient for a nonzero cubic tilt. -/
theorem nonzero_omitted (s : ℕ) (hs : 0<s) {k ε : ℝ} (hk : k≠0) (he : 0<ε) :
    ∃ L ∈ Ioo 0 ε, iteratedDeriv s (fun z => exp (-L*exp (k*z))) 0 / (s.factorial:ℝ) ≠ 0 := by
  have hP : P s ≠ 0 := by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
    intro hz
    have h := (low_coeff n).2
    simp [hz] at h
  have ex : ∃u∈Ioo (-ε) 0, (P s).eval u ≠ 0 := by
    by_contra! all
    apply Set.Ioo_infinite (show -ε<(0:ℝ) by linarith)
    exact (finite_setOf_isRoot hP).subset (fun u hu => all u hu)
  obtain ⟨u,hu,hv⟩:=ex
  refine ⟨-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
  rw [derivative_identity];simp only [mul_zero,exp_zero,neg_neg,mul_one]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk) (exp_pos _).ne') hv)
    (by exact_mod_cast Nat.factorial_ne_zero s)
end SelfNormalized.BetaLimitCoefficient
#print axioms SelfNormalized.BetaLimitCoefficient.nonzero_omitted
