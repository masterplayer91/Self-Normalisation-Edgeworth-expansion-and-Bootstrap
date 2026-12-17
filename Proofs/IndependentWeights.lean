import IndependentStructure
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Real MeasureTheory Specification
open scoped BigOperators

/-- A power of an endpoint times its small Gaussian tail is absorbed either
by the appropriate log-dimension power or by one unit across all p faces. -/
theorem logarithmicWeight {p:ℕ}(hp:0<p){r x θ s:ℝ}(r0:0≤r)(r6:r≤6)(x0:0≤x)(t0:0≤θ)
    (ts:θ≤s)(tail:θ≤exp (-x^2/2)):
    (1+x)^r*θ ≤ exp 36 * (ell p)^(r/2) * (s+(p:ℝ)⁻¹):=by
  have hp0:0<(p:ℝ):=by exact_mod_cast hp
  have hl:1≤ell p:=by
    dsimp [ell];have h:=log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)
    linarith
  have sr:1≤sqrt (ell p):=by rw [Real.le_sqrt (by norm_num) (by linarith)];simpa using hl
  have rl:1≤(ell p)^(r/2):=one_le_rpow hl (by positivity)
  have E: (3:ℝ)^r ≤exp 36:=by
    calc _≤(3:ℝ)^(6:ℝ):=rpow_le_rpow_of_exponent_le (by norm_num) r6
         _ = (3:ℝ)^(6:ℕ):=Real.rpow_natCast _ _
         _≤ exp (6:ℝ)^(6:ℕ):=pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (6:ℝ)]) 6
         _=exp 36:=by rw [← Real.exp_nat_mul];norm_num
  by_cases hx:x≤2*sqrt (ell p)
  · have h:1+x≤3*sqrt (ell p):=by linarith
    have w:(1+x)^r≤exp 36*(ell p)^(r/2):=by
      calc _≤(3*sqrt (ell p))^r:=Real.rpow_le_rpow (by positivity) h r0
           _=3^r*(ell p)^(r/2):=by rw [Real.mul_rpow (by norm_num) (sqrt_nonneg _),sqrt_eq_rpow,← Real.rpow_mul (by linarith : 0≤ell p)];ring_nf
           _≤_:=mul_le_mul_of_nonneg_right E (by positivity)
    exact mul_le_mul w (ts.trans (le_add_of_nonneg_right (by positivity))) t0 (by positivity)
  · have hpoly:(1+x)^r≤exp (36+x^2/4):=by
      calc _≤(1+x)^(6:ℝ):=rpow_le_rpow_of_exponent_le (by linarith) r6
           _=(1+x)^(6:ℕ):=Real.rpow_natCast _ _
           _≤(exp x)^(6:ℕ):=pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) 6
           _=exp (6*x):=by rw [←Real.exp_nat_mul];norm_num
           _≤_:=Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x/2-6)])
    have hs:=Real.sq_sqrt (show 0≤ell p by linarith)
    have xx:=pow_le_pow_left₀ (show 0≤2*sqrt (ell p) by positivity) (le_of_lt (lt_of_not_ge hx)) 2
    have far:exp (-x^2/4)≤(p:ℝ)⁻¹:=by
      rw [←Real.exp_log hp0,←Real.exp_neg,exp_le_exp]
      dsimp [ell] at hs xx
      nlinarith [xx]
    calc _≤exp (36+x^2/4)*exp (-x^2/2):=mul_le_mul hpoly tail t0 (exp_pos _).le
         _=exp 36*exp (-x^2/4):=by rw [←exp_add,←exp_add];congr 1;ring
         _≤exp 36*(p:ℝ)⁻¹:=mul_le_mul_of_nonneg_left far (exp_pos _).le
         _≤_:=mul_le_mul (by simpa using mul_le_mul_of_nonneg_left rl (exp_pos 36).le)
                    (le_add_of_nonneg_left (t0.trans ts)) (by positivity) (by positivity)

end SelfNormalized.IndependentExpansion
