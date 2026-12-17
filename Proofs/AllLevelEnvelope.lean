import RareLog

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix
open scoped BigOperators
open SelfNormalized.Specification SelfNormalized.Occupancy SelfNormalized.Experiments SelfNormalized.RowCoefficient

/-- Exactly the exp(Cm log (emD)+Cm log (1+k)) all-level sieve envelope, with the
same constants for all orthants, both endpoint conventions, and all k,m,D. -/
theorem all_levels_exponential {κ K B:ℝ} (hk:0<κ) (hK:0<K) (hB:1≤B) :
    ∃ C:ℝ,0<C ∧ ∀ {k:ℕ} (P:RowLaw k) (τ x:ℝ) (n m:ℕ) (A R:Mat k) (s:Fin k→Bool) (t:Fin k→ℝ)
      {D H:ℝ},1≤m → 1≤D → 1≤x → 0≤H → (∀i,|t i|≤H) → 1+H≤B*D*x →
      logBudget P τ x n → A*A.transpose=R → (∀i j,R i j=R j i) →
      (∀z, κ*var z≤GaussianOrthant.bil R z z) → (∀z, GaussianOrthant.bil R z z≤ K*var z) →
      |testedQm P τ n m A (ProjectedSandwich.event s t)|≤
        exp (C*m*log (exp 1*m*D)+C*m*log (1+(k:ℝ)))*gaussianBoundary A (ProjectedSandwich.event s t) 0 := by
  let U:=sqrt (2+scoreConstant κ K*κ⁻¹)
  let c₀:ℝ:=2*exp (3/2)*exp 1
  let c₁:=8*U*B
  let C:=4+log c₀+log c₁
  have sc:0≤scoreConstant κ K:=by unfold scoreConstant;positivity
  have u1:1≤U:=by dsimp [U];rw [←sqrt_one];apply sqrt_le_sqrt;nlinarith [mul_nonneg sc (inv_nonneg.mpr hk.le)]
  have b0:0≤B:=by linarith
  have c₀p:1≤c₀:=by dsimp [c₀];nlinarith [Real.add_one_le_exp (3/2),Real.add_one_le_exp 1,
        one_le_mul_of_one_le_of_one_le (show 1≤exp (3/2) from one_le_exp (by norm_num)) (show 1≤exp 1 from one_le_exp (by norm_num))]
  have c₁p:1≤c₁:=by dsimp [c₁];nlinarith [one_le_mul_of_one_le_of_one_le u1 hB]
  refine ⟨C,by dsimp [C];linarith [log_nonneg c₀p,log_nonneg c₁p],?_⟩
  intro k P τ x n m A R s t D H hm hd hx hH ht hb budget fac rs lo hi
  let G:=gaussianBoundary A (ProjectedSandwich.event s t) 0
  have g0:0≤G:=ENNReal.toReal_nonneg
  have v:=tested_all_levels P τ x n m hx budget A R fac rs hk hK lo hi s t hH ht (one_le_mul_of_one_le_of_one_le hB hd) hb
  have kk : sqrt (1+(k:ℝ)) ≤ 1+k := by
    have q:1≤1+(k:ℝ):=by linarith [Nat.cast_nonneg k (α:=ℝ)]
    apply (le_abs_self _).trans (abs_le_of_sq_le_sq _ (zero_le_one.trans q))
    rw [sq_sqrt (zero_le_one.trans q)];nlinarith
  have db:0≤B*D:=mul_nonneg b0 (zero_le_one.trans hd)
  have en:8*(1+(k:ℝ))*(((m:ℝ)+1)*U*sqrt (1+(k:ℝ)))*(B*D)≤c₁*((m:ℝ)+1)*D*(1+(k:ℝ))^2 := by
    calc _ ≤ 8*(1+(k:ℝ))*(((m:ℝ)+1)*U*(1+(k:ℝ)))*(B*D) := by gcongr
         _ = _ := by dsimp [c₁];ring
  have en' := pow_le_pow_left₀ (show 0≤8*(1+(k:ℝ))*(((m:ℝ)+1)*U*sqrt (1+(k:ℝ)))*(B*D) by dsimp [U];positivity) en m
  have pe := polynomial_envelope_exp m k hm hd c₀p c₁p
  apply v.trans
  change G*c₀*((m:ℝ)+1)^2*(_)^m ≤ exp _*G
  rw [mul_comm (exp _) G]
  simp only [mul_assoc G]
  apply mul_le_mul_of_nonneg_left _ g0
  apply le_trans _ pe
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left en' (sq_nonneg ((m:ℝ)+1))) (show 0≤c₀ by linarith)

end SelfNormalized.RareGaussian
