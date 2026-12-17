import SelfNormalized.Section832Gate
import SelfNormalized.Section832Rate
import Mathlib.Tactic.GCongr
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Gate

variable {k P V N F Z D L h B : ℝ}

/-- This is the coefficient multiplying the fourth and mark budgets.
The polynomial in the cardinality has degree eight. -/
def price (P L : ℝ) := (3*P+36*L^2)*8*(16*L^4+L^2)

theorem fee_ceiling (pn : 0 ≤ P) (kn : 0 ≤ k) (np : 0 < N)
    (fn : 0 ≤ F) (zn : 0 ≤ Z) (d1 : 1 ≤ D) (ln : 0 ≤ L)
    (vn : 0 ≤ V) (v : V ≤ L*(1+k)*√D) :
    fee k P V F N Z ≤ price P L*(1+k)^8 * (D^3*F/N^2 + D^2*Z) := by
  have dn : 0 ≤ D := zero_le_one.trans d1
  let r := 1+k
  have r1 : 1 ≤ r := le_add_of_nonneg_right kn
  have rn : 0 ≤ r := zero_le_one.trans r1
  have kr : k ≤ r := le_add_of_nonneg_left zero_le_one
  have s : V^2 ≤ L^2*r^2*D :=
    (pow_le_pow_left₀ vn v 2).trans_eq (by rw [mul_pow,mul_pow,sq_sqrt dn])
  have q : V^4 ≤ L^4*r^4*D^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg V) s 2).trans_eq (by ring)
  have c : 3*P + 18*(V^2*(2*k)) ≤ (3*P+36*L^2)*r^3*D := by
    have one : 3*P ≤ 3*P*r^3*D := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1)).trans
      (le_mul_of_one_le_right (by positivity) d1)
    have two := mul_le_mul s kr kn (by positivity)
    linarith only [one,two]
  have a : V^4*(16*k*(F/N)/N) ≤ 16*L^4*r^5*D^2*F/N^2 := by
    have m := mul_le_mul q kr kn (by positivity)
    have h := mul_le_mul_of_nonneg_right m (show 0 ≤ 16*F/N^2 by positivity)
    convert h using 1 <;> ring
  have b : V^2*Z ≤ L^2*r^5*D*Z := by
    have z := pow_le_pow_right₀ r1 (by decide : 2 ≤ 5)
    exact mul_le_mul_of_nonneg_right (s.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (sq_nonneg _)) dn)) zn
  unfold fee
  refine (mul_le_mul c (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ)≤8))
    (by positivity) (by positivity)).trans ?_
  let W := (3*P+36*L^2)*8*r^8
  change _ ≤ price P L*r^8*_
  have id : (3*P+36*L^2)*r^3*D*(8*(16*L^4*r^5*D^2*F/N^2 + L^2*r^5*D*Z)) =
      W*(16*L^4*(D^3*F/N^2) + L^2*(D^2*Z)) := by unfold W;ring
  rw [id,show price P L*r^8=W*(16*L^4+L^2) by unfold W price;ring,mul_assoc W]
  apply mul_le_mul_of_nonneg_left _ (show 0≤W by unfold W;positivity)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
#print axioms fee_ceiling
end OrdinaryWildThreeHalves.AdaptiveSieve.Gate
