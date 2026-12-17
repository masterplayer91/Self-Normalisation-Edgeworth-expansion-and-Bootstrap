import BetaScalarCoefficient
namespace SelfNormalized.FixedJetIdentity
open Real Filter Polynomial
open scoped Topology
noncomputable section
theorem unique (s:ℕ) (h:ℕ→ℝ) (pos:∀ᶠ n in atTop,0<h n) (small:Tendsto h atTop (𝓝 0))
    (P:Polynomial ℝ) {C:ℝ} (bd:∀ᶠ n in atTop, |P.eval (h n)|≤C*(h n)^(s+1)):
    ∀j≤s,P.coeff j=0 := by
  induction s generalizing P with
  | zero =>
    have u:= (small.pow 1).const_mul C
    simp only [pow_one,mul_zero] at u
    have v:=squeeze_zero' (Eventually.of_forall (fun n=>abs_nonneg (P.eval (h n)))) (by simpa using bd) u
    have a:=((P.continuous.continuousAt.tendsto).comp small).abs
    have eq:=tendsto_nhds_unique a v
    simp at eq
    rw [←P.coeff_zero_eq_eval_zero] at eq
    intro j hj
    simpa [Nat.eq_zero_of_le_zero hj] using eq
  | succ s ih =>
    have u:= (small.pow (s+1+1)).const_mul C
    simp only [zero_pow (by omega:s+1+1≠0),mul_zero] at u
    have v:=squeeze_zero' (Eventually.of_forall (fun n=>abs_nonneg (P.eval (h n)))) bd u
    have a:=((P.continuous.continuousAt.tendsto).comp small).abs
    have eq:=tendsto_nhds_unique a v
    simp at eq
    rw [←P.coeff_zero_eq_eval_zero] at eq
    have decomp:Polynomial.X*P.divX=P:=by simpa only [eq,map_zero,add_zero] using X_mul_divX_add P
    have b:∀ᶠ n in atTop, |P.divX.eval (h n)|≤C*(h n)^(s+1):=by
      filter_upwards [pos,bd] with n hp B
      have fe:=congrArg (Polynomial.eval (h n)) decomp
      simp only [eval_mul,eval_X] at fe
      rw [←fe,abs_mul,abs_of_pos hp,pow_succ] at B
      apply (mul_le_mul_iff_of_pos_left hp).mp
      nlinarith only [B]
    intro j hj
    cases j with
    | zero=>exact eq
    | succ j=>simpa only [coeff_divX] using ih P.divX b j (by omega)
end
end SelfNormalized.FixedJetIdentity
#print axioms SelfNormalized.FixedJetIdentity.unique
