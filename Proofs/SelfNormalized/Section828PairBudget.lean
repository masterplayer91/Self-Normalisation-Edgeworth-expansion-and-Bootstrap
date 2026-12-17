import SelfNormalized.Section828PairAlgebra
open Real
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000
variable {n m k j:ℕ} {B L d r A C D:ℝ} {f f' g F F' G:ℂ}

/-- Multiplying one or two distinguished entries and at most n ordinary
entries costs at most ten times the square of the relative scale. -/
theorem pair_exponents (hk:k≤2) (hm:m≤n) (np:0<(n:ℝ)) (cn:0≤C):
    k*C^2+((k:ℝ)^2-k)*C^2+
      (m*(C^2/n)+((m:ℝ)^2-m)*(C/n)^2)+2*(k*C)*(m*(C/n))≤10*C^2:=by
  have b:(k:ℝ)≤2:=by exact_mod_cast hk
  have e:(m:ℝ)≤n:=by exact_mod_cast hm
  have aux (z:ℝ) (hz:0≤z):(m:ℝ)*(z/n)≤z:=by
    exact (mul_le_mul_of_nonneg_right e (div_nonneg hz np.le)).trans_eq
      (by field_simp)
  have u:=mul_le_mul_of_nonneg_right b cn
  have v:=aux C cn
  have p₁:=pow_le_pow_left₀ (by positivity) u 2
  have p₂:=pow_le_pow_left₀ (by positivity) v 2
  have p₃:=mul_le_mul u v (by positivity) (by positivity)
  have p₄:=aux (C^2) (sq_nonneg _)
  have p₅:0≤(m:ℝ)*(C/n)^2:=by positivity
  linarith only [p₁,p₂,p₃,p₄,p₅]

theorem pair_ordinary (dp:0<D) (du:D≤1) (lb:1≤L) (np:0<(n:ℝ))
    (hf:‖f‖≤D) (hf':‖f'‖≤D) (hg:‖g‖≤D)
    (hfg:‖f-g‖≤L/(√(n:ℝ))^3) (hfg':‖f'-g‖≤L/(√(n:ℝ))^3)
    (hs:‖f+f'-2*g‖≤L/(√(n:ℝ))^4):
    PairBudget f f' g D ((L/(D*√(n:ℝ)))/n) ((L/(D*√(n:ℝ)))^2/n):=by
  have lp:=zero_lt_one.trans_le lb
  have tp:=sqrt_pos_of_pos np
  have u:D*((L/(D*√(n:ℝ)))/n)=L/(√(n:ℝ))^3:=by
    rw [pow_succ _ 2,sq_sqrt np.le]
    field_simp
    ring
  refine ⟨hf,hf',hg,hfg.trans_eq u.symm,hfg'.trans_eq u.symm,hs.trans ?_⟩
  have t:1≤L/D:=(one_le_div dp).mpr (du.trans lb)
  refine (le_mul_of_one_le_right (by positivity) t).trans_eq ?_
  rw [show (√(n:ℝ))^4=(n:ℝ)^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt np.le],
    div_pow,mul_pow,sq_sqrt np.le]
  field_simp
  ring

theorem pair_special (dp:0<D) (du:D≤1) (lb:1≤L) (bb:1≤B) (np:0<(n:ℝ))
    (hF:‖F‖≤B/(√(n:ℝ))^j) (hF':‖F'‖≤B/(√(n:ℝ))^j) (hG:‖G‖≤B/(√(n:ℝ))^j)
    (hFG:‖F-G‖≤B/(√(n:ℝ))^(j+1)) (hFG':‖F'-G‖≤B/(√(n:ℝ))^(j+1))
    (hS:‖F+F'-2*G‖≤B/(√(n:ℝ))^(j+2)):
    PairBudget F F' G (B/(√(n:ℝ))^j) (L/(D*√(n:ℝ))) ((L/(D*√(n:ℝ)))^2):=by
  have bp:=zero_lt_one.trans_le bb
  have tp:=sqrt_pos_of_pos np
  have aux:1/√(n:ℝ)≤L/(D*√(n:ℝ)):=by
    refine (div_le_div_iff₀ tp (mul_pos dp tp)).mpr ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (du.trans lb) tp.le
  have u:B/(√(n:ℝ))^(j+1)≤B/(√(n:ℝ))^j*(L/(D*√(n:ℝ))):=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aux (by positivity))
    rw [pow_succ,div_mul_div_comm,mul_one]
  refine ⟨hF,hF',hG,hFG.trans u,hFG'.trans u,hS.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) aux 2)
    (by positivity))
  rw [pow_add,div_pow,one_pow,div_mul_div_comm,mul_one]
#print axioms pair_special

end SelfNormalized.TwoRunBounds.Pop
end
