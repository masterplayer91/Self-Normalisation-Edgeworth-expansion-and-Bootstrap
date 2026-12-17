import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def skew (z d:ℂ) : ℂ := z^3/6 - z*d
def skewSum (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) : ℂ :=
  ∑ i, skew (zRow a J x i) (dRow a t J x i)

def response (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  gaussian a t R * (1+quad a t (raw J x-R) + skewSum a t J x)

theorem skew_le (z d:ℂ) : ‖skew z d‖ ≤ 2*radius z d^3 :=by
  have aux:‖z‖≤radius z d:=le_add_of_nonneg_right (sqrt_nonneg _)
  have h:‖d‖≤radius z d^2:=by linarith [rsq z d,sq_nonneg ‖z‖]
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,norm_mul,norm_pow];norm_num
  linarith only [pow_le_pow_left₀ (norm_nonneg z) aux 3,
    mul_le_mul aux h (norm_nonneg _) (rnon z d),pow_nonneg (rnon z d) 3]

theorem cubic_small {z d:ℂ} (h:radius z d ≤ 1):
    ‖Complex.exp (z-d)-(1+z+core z d+skew z d)‖ ≤ (exp 1 + 4)*radius z d^4:=by
  let r:=radius z d
  have rn:=rnon z d
  have dn:‖d‖≤r^2:=by linarith [rsq z d,sq_nonneg ‖z‖]
  have zn:‖z‖≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
  have d1:‖d‖≤1:=dn.trans (pow_le_one₀ rn h)
  have d2:‖d‖^2≤r^4:=by simpa [←pow_mul] using pow_le_pow_left₀ (norm_nonneg _) dn 2
  have d3:‖d‖^3≤r^4:=(pow_le_pow_of_le_one (norm_nonneg _) d1 (by decide:2≤3)).trans d2
  have zd:‖z‖^2*‖d‖≤r^4:=by
    have a:‖z‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) zn _
    exact (mul_le_mul a dn (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have z2:‖z‖*‖d‖^2≤r^4:=(mul_le_of_le_one_left (sq_nonneg _) (zn.trans h)).trans d2
  have rem:‖d^2/2-z^2*d/2+z*d^2/2-d^3/6‖≤4*r^4:=by
    refine (norm_sub_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans
      ((add_le_add_right (add_le_add_right (norm_sub_le ..) _) _).trans ?_))
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    linarith only [d2,d3,zd,z2,pow_nonneg rn 4]
  rw [show Complex.exp (z-d)-(1+z+core z d+skew z d)=
       Complex.exp (z-d)-(1+(z-d)+(z-d)^2/2+(z-d)^3/6)+(d^2/2-z^2*d/2+z*d^2/2-d^3/6)
       by unfold core skew;ring]
  exact (norm_add_le ..).trans ((add_le_add (small_cubic h) rem).trans_eq (by unfold r;ring))

end OrdinaryWildThreeHalves.EvenFit.One
