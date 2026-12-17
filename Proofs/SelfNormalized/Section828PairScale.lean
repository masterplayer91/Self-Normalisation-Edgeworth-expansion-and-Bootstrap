import SelfNormalized.Section828PairAlgebra
open Real
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000
variable {n m k j:ℕ} {B L d r A C D:ℝ} {f f' g F F' G:ℂ}

/-- Removing at most two factors and two powers of relative normalization
costs at most exp (8*d) in the Gaussian damping. -/
theorem pair_decay (np:0<(n:ℝ)) (hk:k≤2) (dn:0≤d) (rn:0≤r) (rb:r≤2*n):
    exp (-d*r/n)^(n-k)/exp (-d*r/n)^2 ≤ exp (8*d)*exp (-d*r):=by
  have hm:(n:ℝ)≤((n-k:ℕ):ℝ)+2:=by
    exact_mod_cast (show n≤n-k+2 by omega)
  have ra:0≤d*r/n:=by positivity
  have ru:d*r/n≤2*d:=(div_le_iff₀ np).mpr
    ((mul_le_mul_of_nonneg_left rb dn).trans_eq (by ring))
  have en:(n:ℝ)*(d*r/n)=d*r:=by field_simp
  rw [←exp_nat_mul,←exp_nat_mul,←exp_sub,←exp_add,exp_le_exp]
  norm_num
  rw [neg_div]
  linarith only [mul_le_mul_of_nonneg_right hm ra,ru,en]

theorem pair_scale (shape:(k=1 ∧ j=4) ∨ (k=2 ∧ j=3)) (np:0<(n:ℝ))
    (dp:0<D):
    (n:ℝ)^k*((B/(√(n:ℝ))^j)^k*D^(n-k)*(10*(L/(D*√(n:ℝ)))^2))=
      10*B^k*L^2/(n:ℝ)^2*(D^(n-k)/D^2):=by
  have deg:j*k=2*(k+1):=by rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have sq:=(sq_sqrt np.le)
  rw [div_pow,←pow_mul,deg,pow_mul,sq,div_pow,mul_pow,sq,pow_succ _ k]
  field_simp
  ring

#print axioms pair_decay
#print axioms pair_scale

end SelfNormalized.TwoRunBounds.Pop
end
