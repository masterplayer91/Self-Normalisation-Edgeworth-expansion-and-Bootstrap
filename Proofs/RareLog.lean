import RareEnvelope

noncomputable section
namespace SelfNormalized.RareGaussian
open Real
open scoped BigOperators

/-- From a polynomial mass bound for every signed intersection to the exponential coefficient
envelope used by the finite sieve. Both constants are fixed independently of k,m,D. -/
theorem polynomial_envelope_exp (m k:ℕ) {D c₀ c₁:ℝ} (hm:1≤m) (hd:1≤D) (hc₀:1≤c₀) (hc₁:1≤c₁) :
    let C:=4+log c₀+log c₁
    c₀*((m:ℝ)+1)^2*(c₁*((m:ℝ)+1)*D*(1+(k:ℝ))^2)^m ≤
      exp (C*m*log (exp 1*m*D)+C*m*log (1+(k:ℝ))) := by
  intro C
  let X:=exp 1*(m:ℝ)*D
  have m1:(1:ℝ)≤m:=by exact_mod_cast hm
  have mp:0<(m:ℝ):=by linarith
  have dp:0<D:=by linarith
  have c0:0<c₀:=by linarith
  have c1:0<c₁:=by linarith
  have x1:exp 1≤X := by dsimp [X];calc exp 1≤exp 1*m:=le_mul_of_one_le_right (exp_pos _).le m1
                                      _ ≤ exp 1*m*D:=le_mul_of_one_le_right (by positivity) hd
  have xl:1≤log X:=by simpa using log_le_log (exp_pos _) x1
  have mm:(m:ℝ)+1≤exp 1*m:=by nlinarith [Real.add_one_le_exp 1,mul_nonneg (show 0≤exp 1-2 by linarith [Real.add_one_le_exp 1]) mp.le]
  have xx : ((m:ℝ)+1)*D≤X:=mul_le_mul_of_nonneg_right mm dp.le
  have lm : log ((m:ℝ)+1)≤log X:=log_le_log (by positivity) ((le_mul_of_one_le_right (by positivity) hd).trans xx)
  have ld : log (((m:ℝ)+1)*D) ≤ log X:=log_le_log (by positivity) xx
  have lk : 0≤log (1+(k:ℝ)):=log_nonneg (by linarith [Nat.cast_nonneg k (α:=ℝ)])
  have lc0:=log_nonneg hc₀
  have lc1:=log_nonneg hc₁
  have cpp:2≤C:=by dsimp [C];linarith
  have mL:(1:ℝ)≤m * log X:=one_le_mul_of_one_le_of_one_le m1 xl
  have c0e : log c₀ ≤ log c₀*(m*log X):=le_mul_of_one_le_right lc0 mL
  have c1e : (m:ℝ)*log c₁≤(m:ℝ)*log c₁*log X:=le_mul_of_one_le_right (mul_nonneg mp.le lc1) xl
  have me : log X ≤ (m:ℝ)*log X:=le_mul_of_one_le_left (by linarith) m1
  have ke : 2*((m:ℝ)*log (1+(k:ℝ))) ≤ C*((m:ℝ)*log (1+(k:ℝ))):=
    mul_le_mul_of_nonneg_right cpp (mul_nonneg mp.le lk)
  rw [←Real.log_le_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by positivity) (by positivity),
    log_mul c0.ne' (by positivity),log_pow, log_pow]
  rw [show c₁*((m:ℝ)+1)*D*(1+(k:ℝ))^2=c₁*(((m:ℝ)+1)*D)*(1+(k:ℝ))^2 by ring,
    log_mul (by positivity) (by positivity),log_mul c1.ne' (by positivity),log_pow]
  change _ ≤ C*m*log X+C*m*_
  norm_num1
  have lmm := lm.trans me
  calc
    _ ≤ log c₀*(m*log X) + 2*(m*log X) + m*(log c₁ + log X + 2*log (1+(k:ℝ))) := by
      gcongr
    _ = log c₀*(m*log X)+3*(m*log X)+(m:ℝ)*log c₁+2*((m:ℝ)*log (1+(k:ℝ))) := by ring
    _ ≤ log c₀*(m*log X)+3*(m*log X)+(m:ℝ)*log c₁*log X+C*((m:ℝ)*log (1+(k:ℝ))) := by gcongr
    _ ≤ _ := by dsimp [C];nlinarith only [mL]

end SelfNormalized.RareGaussian
