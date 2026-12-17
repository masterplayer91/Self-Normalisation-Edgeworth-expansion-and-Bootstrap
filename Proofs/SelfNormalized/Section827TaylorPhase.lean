import SelfNormalized.Section827TaylorBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u v w : ℝ} {x y : ℂ}


namespace Scaled

theorem odd_head (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1) (hn:‖Complex.exp (-x)‖≤1):
    ‖(Complex.exp x-Complex.exp (-x))/2 - (x+x^3/6)‖≤8*v^5:=by
  have h:=rem5 hx he
  have g:=rem5 ((norm_neg x).le.trans hx) hn
  rw [show (Complex.exp x-Complex.exp (-x))/2 - (x+x^3/6)=
    ((Complex.exp x-(1+x+x^2/2+x^3/6+x^4/24))-
    (Complex.exp (-x)-(1+(-x)+(-x)^2/2+(-x)^3/6+(-x)^4/24)))/2 by ring,
    norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
    ((norm_sub_le ..).trans ((add_le_add h g).trans_eq (by ring)))

theorem even_head (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1) (hn:‖Complex.exp (-x)‖≤1):
    ‖(Complex.exp x+Complex.exp (-x))/2 - (1+x^2/2+x^4/24)‖≤8*v^6:=by
  have h:=rem6 hx he
  have g:=rem6 ((norm_neg x).le.trans hx) hn
  rw [show (Complex.exp x+Complex.exp (-x))/2 - (1+x^2/2+x^4/24)=
    ((Complex.exp x-(1+x+x^2/2+x^3/6+x^4/24+x^5/120))+
    (Complex.exp (-x)-(1+(-x)+(-x)^2/2+(-x)^3/6+(-x)^4/24+(-x)^5/120)))/2 by ring,
    norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
    ((norm_add_le ..).trans ((add_le_add h g).trans_eq (by ring)))

theorem ratio_pow (hx:‖x‖≤v) (m:ℕ) {k:ℕ} (hk:1≤k):‖x^m/(k:ℂ)‖≤v^m:=by
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact (div_le_self (by positivity) (by exact_mod_cast hk)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx _)

theorem odd_phase (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1) (hn:‖Complex.exp (-x)‖≤1)
    (hy:‖y‖≤v^2) (hg:‖Complex.exp y‖≤1):
    ‖(Complex.exp (x+y)-Complex.exp (-x+y))/2 - (x+x^3/6+x*y)‖≤24*v^5:=by
  have z:0≤v:=(norm_nonneg _).trans hx
  have h:‖((Complex.exp x-Complex.exp (-x))/2 - (x+x^3/6))*Complex.exp y‖≤8*v^5:=by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (odd_head hx he hn)
  have b:‖x*(Complex.exp y-(1+y))‖≤8*v^5:=by
    rw [norm_mul]
    exact (mul_le_mul hx (rem2 hy hg) (norm_nonneg _) z).trans_eq (by ring)
  have d:‖(x^3/6)*(Complex.exp y-1)‖≤8*v^5:=by
    have a:‖x^3/6‖≤v^3:=by simpa using ratio_pow hx 3 (k:=6) (by omega)
    rw [norm_mul]
    exact (mul_le_mul a (rem1 hy hg) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Complex.exp_add,Complex.exp_add]
  rw [show (Complex.exp x*Complex.exp y-Complex.exp (-x)*Complex.exp y)/2-(x+x^3/6+x*y)=
    ((Complex.exp x-Complex.exp (-x))/2 - (x+x^3/6))*Complex.exp y+
    x*(Complex.exp y-(1+y))+(x^3/6)*(Complex.exp y-1) by ring]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h b)) d).trans_eq
    (by ring))

theorem even_phase (hx:‖x‖≤v) (he:‖Complex.exp x‖≤1) (hn:‖Complex.exp (-x)‖≤1)
    (hy:‖y‖≤v^2) (hg:‖Complex.exp y‖≤1):
    ‖(Complex.exp (x+y)+Complex.exp (-x+y))/2 -
      (1+x^2/2+x^4/24+y+y^2/2+x^2*y/2)‖≤32*v^6:=by
  have z:0≤v:=(norm_nonneg _).trans hx
  have h:‖((Complex.exp x+Complex.exp (-x))/2 - (1+x^2/2+x^4/24))*Complex.exp y‖≤8*v^6:=by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (even_head hx he hn)
  have g:‖Complex.exp y-(1+y+y^2/2)‖≤8*v^6:=(rem3 hy hg).trans_eq (by ring)
  have b:‖(x^2/2)*(Complex.exp y-(1+y))‖≤8*v^6:=by
    have a:‖x^2/2‖≤v^2:=by simpa using ratio_pow hx 2 (k:=2) (by omega)
    rw [norm_mul]
    exact (mul_le_mul a (rem2 hy hg) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have d:‖(x^4/24)*(Complex.exp y-1)‖≤8*v^6:=by
    have a:‖x^4/24‖≤v^4:=by simpa using ratio_pow hx 4 (k:=24) (by omega)
    rw [norm_mul]
    exact (mul_le_mul a (rem1 hy hg) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Complex.exp_add,Complex.exp_add]
  rw [show (Complex.exp x*Complex.exp y+Complex.exp (-x)*Complex.exp y)/2-
      (1+x^2/2+x^4/24+y+y^2/2+x^2*y/2)=
    ((Complex.exp x+Complex.exp (-x))/2 - (1+x^2/2+x^4/24))*Complex.exp y+
    (Complex.exp y-(1+y+y^2/2))+((x^2/2)*(Complex.exp y-(1+y))+
    (x^4/24)*(Complex.exp y-1)) by ring]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h g))
    ((norm_add_le ..).trans (add_le_add b d))).trans_eq (by ring))
end Scaled

#print axioms Scaled.even_phase

end SelfNormalized.TwoRunBounds
end
