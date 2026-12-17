import ScaledMonomialWindow
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open EmpiricalTwoBands TrueBoundedComponent EmpiricalCube
/-- Exponential damping absorbs the polynomial covering number uniformly
over every positive integer sample size. -/
theorem absorb_exp (d:ℕ){c:ℝ}(cp:0<c):∃C:ℝ,0<C ∧ ∀{x:ℝ},0≤x→x^d*exp (-(c*x))≤C:=by
  let C:ℝ:=(d.factorial:ℝ)/c^d
  have fp:0<(d.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos d
  refine ⟨C,div_pos fp (pow_pos cp d),?_⟩
  intro x xp
  have w:=Real.pow_div_factorial_le_exp (c*x) (mul_nonneg cp.le xp) d
  rw [mul_pow] at w
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  dsimp only [C];rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos cp _)]
  exact (by linarith only [(div_le_iff₀ fp).mp w] : x^d*c^d≤(d.factorial:ℝ)*exp (c*x))

theorem polynomial_window_cost (p k:ℕ){A L e:ℝ}(ap:0<A)(lp:0<L)(ep:0<e):
    ∃D:ℝ,0<D ∧ ∀n:ℕ,0<n→budget n k L (A*maxFreq n p) e≤D/(n:ℝ):=by
  let d:=11+5*p;let J:=d*k
  let c:=e^2/64
  let V:=2+2*L*A
  have cp:0<c:=by dsimp [c];positivity
  have vp:0<V:=by dsimp [V];positivity
  obtain ⟨U,up,dec⟩:=absorb_exp (J+1) cp
  obtain ⟨W,wp,dec1⟩:=absorb_exp 1 (show 0<e^2/16 by positivity)
  refine ⟨4*V^k*U+W,by positivity,?_⟩
  intro n hn
  let x:ℝ:=n
  have xp:0<x:=by dsimp [x];exact_mod_cast hn
  have x1:1≤x:=by dsimp [x];exact_mod_cast hn
  have xd:1≤x^d:=one_le_pow₀ x1
  have fr:maxFreq n p=x^d:=by dsimp only [maxFreq,x,d];norm_cast
  have step:0≤2*L*(A*x^d):=by positivity
  have bd:((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)≤V*x^d:=by
    rw [Nat.cast_add,Nat.cast_one];have z:=Nat.ceil_lt_add_one step
    dsimp only [V];nlinarith only [z,xd]
  have bdk:((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)^k≤V^k*x^J:=by simpa only [mul_pow,←pow_mul,J] using pow_le_pow_left₀ (Nat.cast_nonneg _) bd k
  have bound:=mul_le_mul_of_nonneg_right bdk (show 0≤4*exp (-(c*x)) by positivity)
  have wb:=mul_le_mul_of_nonneg_right bound xp.le
  have dw:=mul_le_mul_of_nonneg_left (dec xp.le) (show 0≤4*V^k by positivity)
  have d1:=dec1 xp.le;rw [pow_one] at d1
  rw [le_div_iff₀ xp];unfold budget cost;rw [fr]
  change (((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)^k*4*exp (-x*e^2/64)+exp (-x*e^2/16))*x≤_
  rw [show -x*e^2/64= -(c*x) by dsimp only [c];ring,
      show -x*e^2/16= -((e^2/16)*x) by ring]
  rw [pow_succ] at dw
  linarith only [wb,dw,d1]
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.polynomial_window_cost
