import SelfNormalized.Section832Pass
import SelfNormalized.Section834Tilt
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

open OrdinaryWildThreeHalves.AdaptiveSieve
open OrdinaryWildThreeHalves.AdaptiveSieve.Gate

/-- F divided by n² is the normalized sum of fourth powers on J.
G is the squared Frobenius discrepancy and H the squared mean norm. -/
def width (k K V F N G H : ℝ) :=
  (K+K^2*(V^2*(2*k)))*V^4*16*k*(F/N^2) + (2+16*V^4)*G + 16*V^2*H

def wConst (K L : ℝ) := (K+2*K^2*L^2)*L^4*16 + (2+16*L^4)+16*L^2

variable {k L F N G H Z c d : ℝ}

/-- The D³ charge also bounds the Gram and recentering terms in
the Fourier approximation. -/
theorem width_bound (kn : 0 ≤ k) (an : 0 ≤ K) (ln : 0 ≤ L)
    (fn : 0 ≤ F) (gn : 0 ≤ G) (hn : 0 ≤ H) (dn : 1 ≤ D) :
    width k K (L*(1+k)*√D) F N G H ≤
    wConst K L*(1+k)^8 * (D^3*F/N^2+D^2*G+D*H) := by
  let t := 1+k
  have dp : 0 ≤ D := zero_le_one.trans dn
  have tn : 1 ≤ t := le_add_of_nonneg_right kn
  have tp : 0 ≤ t := zero_le_one.trans tn
  have kt : k ≤ t := le_add_of_nonneg_left zero_le_one
  have s : (L*t*√D)^2=L^2*t^2*D := by rw [mul_pow,mul_pow,sq_sqrt dp]
  have f : (L*t*√D)^4=L^4*t^4*D^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,s];ring
  have c1 : K+K^2*((L*t*√D)^2*(2*k)) ≤ (K+2*K^2*L^2)*t^3*D := by
    rw [s]
    have x := (le_mul_of_one_le_right an (one_le_pow₀ (n:=3) tn)).trans
      (le_mul_of_one_le_right (by positivity) dn)
    have y := mul_le_mul_of_nonneg_left kt (show 0 ≤ 2*K^2*L^2*t^2*D by positivity)
    linarith only [x,y]
  have c2 : 2+16*(L*t*√D)^4 ≤ (2+16*L^4)*t^8*D^2 := by
    rw [f]
    have x : 1 ≤ t^8*D^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ tn) (one_le_pow₀ dn)
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tn (by decide:4≤8))
        (show 0 ≤ 16*L^4*D^2 by positivity)
    linarith only [x,y]
  have c3 : 16*(L*t*√D)^2 ≤ 16*L^2*t^8*D := by
    rw [s]
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tn (by decide:2≤8))
        (show 0 ≤ 16*L^2*D by positivity)
    linarith only [y]
  have c4 : (K+K^2*((L*t*√D)^2*(2*k)))*(L*t*√D)^4*16*k*(F/N^2) ≤
      ((K+2*K^2*L^2)*L^4*16)*t^8*(D^3*F/N^2) := by
    apply le_trans (b:= (K+2*K^2*L^2)*t^3*D*(L*t*√D)^4*16*t*(F/N^2))
    · gcongr
    rw [f];exact le_of_eq (by ring)
  have c5 := mul_le_mul_of_nonneg_right c2 gn
  have c6 := mul_le_mul_of_nonneg_right c3 hn
  let E := D^3*F/N^2+D^2*G+D*H
  have x : D^3*F/N^2 ≤ E := by unfold E;exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have y : D^2*G ≤ E := by unfold E;exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have z : D*H ≤ E := by unfold E;exact le_add_of_nonneg_left (by positivity)
  unfold width wConst
  change _ ≤ _ * t^8 * E
  rw [add_mul _ (16*L^2) (t^8), add_mul _ (16*L^2*t^8) E,add_mul _ (2+16*L^4) (t^8), add_mul _ ((2+16*L^4)*t^8) E]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact c4.trans (mul_le_mul_of_nonneg_left x (by positivity))
  · exact c5.trans ((le_of_eq (by ring : (2+16*L^4)*t^8*D^2*G=(2+16*L^4)*t^8*(D^2*G))).trans
       (mul_le_mul_of_nonneg_left y (by positivity)))
  · exact c6.trans ((le_of_eq (by ring : 16*L^2*t^8*D*H=16*L^2*t^8*(D*H))).trans
       (mul_le_mul_of_nonneg_left z (by positivity)))
#print axioms width_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
