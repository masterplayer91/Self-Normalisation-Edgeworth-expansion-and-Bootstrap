import SelfNormalized.Section835Gram
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

def energyConst (B : ℝ) := 128*(B^2+1)^2

theorem line_sq {x w a b B : ℝ} (bw : |w| ≤ B) :
    (w*(x-a)-b)^2 ≤ 4*(B^2+1)*(1+a^2+b^2)*(1+x^2) := by
  have h : w^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bw 2
  have u : (x-a)^2 ≤ 2*(1+a^2+b^2)*(1+x^2) := by
    nlinarith only [sq_nonneg (x+a),sq_nonneg b,sq_nonneg (a*x),sq_nonneg (b*x)]
  have c := mul_le_mul h u (sq_nonneg _) (sq_nonneg _)
  nlinarith only [c,sq_nonneg (w*(x-a)+b),sq_nonneg b,sq_nonneg (a*x),sq_nonneg (b*x),
    sq_nonneg a,sq_nonneg x]

theorem line_four {x w a b B L : ℝ} (bw : |w| ≤ B)
    (low : (n:ℝ)/2*(1+a^2+b^2) ≤ L^2) :
    (n:ℝ)^2*(w*(x-a)-b)^4 ≤ energyConst B * L^4 * (x^4+1) := by
  have e : (n:ℝ)*(w*(x-a)-b)^2 ≤ 8*(B^2+1)*L^2*(1+x^2) := by
    have h := mul_le_mul_of_nonneg_left (line_sq (a:=a) (b:=b) (x:=x) bw)
      (Nat.cast_nonneg (α:=ℝ) n)
    apply h.trans
    have k := mul_le_mul_of_nonneg_left low (show 0 ≤ 8*(B^2+1)*(1+x^2) by positivity)
    linarith only [k]
  have y := pow_le_pow_left₀ (by positivity) e 2
  have st : (1+x^2)^2 ≤ 2*(x^4+1) := by nlinarith only [sq_nonneg (1-x^2)]
  calc
    _ = ((n:ℝ)*(w*(x-a)-b)^2)^2 := by ring
    _ ≤ _ := y
    _ = (8*(B^2+1)*L^2)^2*(1+x^2)^2 := by ring
    _ ≤ (8*(B^2+1)*L^2)^2*(2*(x^4+1)) := mul_le_mul_of_nonneg_left st (sq_nonneg _)
    _ = _ := by unfold energyConst;ring

theorem leverage_four [NeZero n] {x w a b B L : ℝ} (bw : |w| ≤ B)
    (low : (n:ℝ)/2*(1+a^2+b^2) ≤ L^2) (lp : 0 < L)
    (dn : 0 ≤ D) (eq : r = D^3/(n:ℝ)^2) :
    D^3*((w*(x-a)-b)/L)^4 ≤ energyConst B * (r*x^4+r) := by
  have np : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  rw [eq,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (line_four (x:=x) bw low)
      (show 0 ≤ D^3/(n:ℝ)^2 by positivity)
  apply le_trans _ (le_trans h (le_of_eq (by ring)))
  apply le_of_eq
  field_simp
  ring

#print axioms leverage_four
end OrdinaryWildThreeHalves.Calibration.Endpoints
