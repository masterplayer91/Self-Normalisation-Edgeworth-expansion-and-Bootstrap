import SelfNormalized.Section822Row
import SelfNormalized.Section814CorrData
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def base (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (J:Fin k→Fin p) :=
  popQuadraticForm P J a/(2*n)

theorem base_as (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (J:Fin k→Fin p) :
    base P n a J=quad a 0 (pop J P)/n := by
  simp only [quad,Complex.ofReal_zero,mul_zero,zero_div,zero_mul,sum_const_zero,sub_zero]
  change popQuadraticForm P J a/(2*n) = popQuadraticForm P J a/2/n
  ring

theorem base_bound {a:Fin k→ℂ} {V:ℝ} (data:dataClass P M κ U)
    (J:Fin k→Fin p) (n:ℕ) (wv:(∑j,‖a j‖)≤V) :
    ‖base P n a J‖ ≤ V^2/n := by
  rw [base_as,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have t:=quad_limit a 0 (pop J P) zero_le_one
    (fun j l=>Section811.pop_corr_le_one P data (J j) (J l))
  simp only [tangentRadius,abs_zero,zero_div,zero_mul,sqrt_zero,add_zero,mul_one] at t
  exact t.trans (pow_le_pow_left₀ (by positivity) wv _)

theorem base_real (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k→Fin p) :
    (base P n (contour θ t) J).re =
       (bil (pop J P) θ θ /2 - bil (pop J P) t t /2)/n := by
  rw [base_as,←Complex.ofReal_natCast,Complex.div_ofReal_re,pop_phase]
  have e:(quad (contour θ 0) 0 (pop J P)).re=bil (pop J P) θ θ/2:=by
    simp [quad,contour,waveArgument,Complex.div_ofNat_re,Complex.re_sum,bil]
    congr 1
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro l _;ring
  rw [e]

theorem base_zero (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ:Vec k) (J:Fin k→Fin p) :
    base P n (contour θ 0) J=↑(bil (pop J P) θ θ/2/n:ℝ) := by
  apply Complex.ext
  · simp [base_real,bil]
  · rw [base_as,←Complex.ofReal_natCast]
    simp [quad,contour,waveArgument,Complex.div_ofNat_im,Complex.im_sum]

theorem exp_base {q:ℂ} {r V:ℝ} (hr:1≤r) (hq:‖Complex.exp q‖≤r) (qv:‖q‖≤V) :
    ‖(1+q)-Complex.exp q‖ ≤ r*(16*V^2) := by
  have a:=shifted 0 q 0 (m:=r) (by simpa using hr) (by simpa using hq)
  simp only [zero_add,sub_zero,Complex.exp_zero,one_mul,norm_zero,add_zero] at a
  rw [norm_sub_rev]
  exact a.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) qv 2) (by norm_num))
    (zero_le_one.trans hr))

end OrdinaryWildThreeHalves.EvenFit.Signed
