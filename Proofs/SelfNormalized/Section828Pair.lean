import SelfNormalized.Section828PairBudget
import SelfNormalized.Section828PairScale
open Real
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000
variable {n m k j:ℕ} {B L d r A C D:ℝ} {f f' g F F' G:ℂ}

/-- A centered pair of product projections contributes order n⁻².
The distinguished factors consist of one quartic term or two cubic terms.
The remaining n−k ordinary factors share a common Gaussian decay. -/
theorem pair_product [NeZero n] (shape:(k=1 ∧ j=4) ∨ (k=2 ∧ j=3))
    (dn:0≤d) (rn:0≤r) (rb:r≤2*n) (bb:1≤B) (lb:1≤L)
    (hf:‖f‖≤exp (-d*r/n)) (hf':‖f'‖≤exp (-d*r/n)) (hg:‖g‖≤exp (-d*r/n))
    (hfg:‖f-g‖≤L/(√(n:ℝ))^3) (hfg':‖f'-g‖≤L/(√(n:ℝ))^3)
    (hs:‖f+f'-2*g‖≤L/(√(n:ℝ))^4)
    (hF:‖F‖≤B/(√(n:ℝ))^j) (hF':‖F'‖≤B/(√(n:ℝ))^j) (hG:‖G‖≤B/(√(n:ℝ))^j)
    (hFG:‖F-G‖≤B/(√(n:ℝ))^(j+1)) (hFG':‖F'-G‖≤B/(√(n:ℝ))^(j+1))
    (hS:‖F+F'-2*G‖≤B/(√(n:ℝ))^(j+2)):
    ‖(n.choose k:ℂ)*(F^k*f^(n-k)+F'^k*f'^(n-k)-2*G^k*g^(n-k))‖≤
      10*B^k*L^2/(n:ℝ)^2*exp (8*d)*exp (-d*r):=by
  have hk:k≤2:=by omega
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have bp:=zero_lt_one.trans_le bb
  have lp:=zero_lt_one.trans_le lb
  let D:=exp (-d*r/n)
  have dp:0<D:=exp_pos _
  have du:D≤1:=exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dn) rn) np.le)
  have a:=pair_special dp du lb bb np hF hF' hG hFG hFG' hS
  have b:=pair_ordinary dp du lb np hf hf' hg hfg hfg' hs
  have prod:=((a.pow k).mul (b.pow (n-k))).both
  have cn:0≤L/(D*√(n:ℝ)):=by positivity
  have cost:=pair_exponents hk (Nat.sub_le n k) np cn
  have cb:(n.choose k:ℝ)≤(n:ℝ)^k:=by exact_mod_cast Nat.choose_le_pow n k
  rw [mul_assoc (2:ℂ),norm_mul,Complex.norm_natCast]
  refine (mul_le_mul cb (prod.trans (mul_le_mul_of_nonneg_left cost
    (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
  rw [pair_scale shape np dp, mul_assoc _ (exp (8*d))]
  exact mul_le_mul_of_nonneg_left (pair_decay np hk dn rn rb) (by positivity)
#print axioms pair_product

end SelfNormalized.TwoRunBounds.Pop
end
