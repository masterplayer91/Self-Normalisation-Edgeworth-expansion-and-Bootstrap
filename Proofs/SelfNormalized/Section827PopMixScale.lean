import SelfNormalized.Section827PopOmit
import SelfNormalized.Section827JetPair
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable {B A F D:ℝ} {f g j q:ℂ}

theorem scale_cost [NeZero n] {k:ℕ} (hk:k≤4) (fo:1≤F) (dn:0≤D):
    (n.choose k:ℝ)*(D*(F/√(n:ℝ))^(2*k+4)) ≤ D/(n:ℝ)^2*F^12:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have fn:0≤F:=zero_le_one.trans fo
  have h:(n.choose k:ℝ)≤(n:ℝ)^k:=by exact_mod_cast Nat.choose_le_pow n k
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [div_pow,show (√(n:ℝ))^(2*k+4)=(n:ℝ)^k*(n:ℝ)^2 by
    rw [show 2*k+4=2*(k+2) by omega,pow_mul,sq_sqrt np.le,pow_add]]
  calc
    _=D/(n:ℝ)^2*F^(2*k+4):=by field_simp;ring
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ fo (by omega)) (by positivity)

theorem layer_charge [NeZero n] {k:ℕ} (hk:k≤4) (fo:1≤F) (dn:0≤D) (_an:0≤A)
    (h:‖f‖≤D*(F/√(n:ℝ))^(2*k+4)) (z:‖g^(n-k)‖≤A):
    ‖(n.choose k:ℂ)*f*g^(n-k)‖≤D/(n:ℝ)^2*F^12*A:=by
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    (scale_cost hk fo dn)) z (norm_nonneg _) (by positivity)

theorem pair_charge (h:JetPair B u f g j q):
    ‖(f^2+g^2)/2-j^2‖≤4*B^2*u^8 ∧ ‖(f^3+g^3)/2‖≤3*B^3*u^10:=by
  have a:=h.two h
  have b:=h.three h h
  rw [←sq,←sq,←sq] at a
  rw [←pow_two,←pow_two,←pow_succ,←pow_succ] at b
  exact ⟨a.trans_eq (by ring),b.trans_eq (by ring)⟩

#print axioms pair_charge
end SelfNormalized.TwoRunBounds.Pop
end
