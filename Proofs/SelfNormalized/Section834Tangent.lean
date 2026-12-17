import SelfNormalized.Section834Mass
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

/-- Tangent error with a moving cutoff. The raw numerator need not
be small. The perturbation enters quadratically in the final bill. -/
theorem tangent_error {t N q A : ℝ} (qn : 0 ≤ q) (tn : |t| ≤ A)
    (scale : 0 ≤ A) :
    A * |(t-N)*√q - (t+t/2*(q-1)-N)| ≤ A^2*(q-1)^2 + N^2 := by
  have h : (√q-1)^2 ≤ (q-1)^2 := by
    have z : q-1 = (√q-1)*(√q+1) := by nlinarith [sq_sqrt qn]
    rw [z,mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left (sqrt_nonneg _)))
  have e : (t-N)*√q - (t+t/2*(q-1)-N) = -(t/2)*(√q-1)^2-N*(√q-1) := by
    have b := congrArg (fun v : ℝ => t*v) (sq_sqrt qn)
    dsimp only at b
    linarith only [b]
  rw [e]
  have f := mul_le_mul_of_nonneg_left (abs_sub (-(t/2)*(√q-1)^2) (N*(√q-1))) scale
  rw [abs_mul,abs_neg,abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_nonneg (sq_nonneg (√q-1)),
    abs_mul] at f
  have g := mul_le_mul_of_nonneg_left tn (show 0 ≤ A*(√q-1)^2 by positivity)
  have k := mul_le_mul_of_nonneg_left h (sq_nonneg A)
  have x := sq_nonneg (A*|√q-1|-|N|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at x
  linarith only [f,g,k,x,sq_nonneg N]

/-- The law of the maximum is bracketed between two no-exceedance
events. A strict excess on the original scale requires only a weak
excess on the lower tangent boundary. -/
theorem tangent_bracket {s q N t z a : ℝ} (qp : 0 < q) (ap : 0 < a)
    (tn : |t| ≤ a)
    (b : a^2*(q-1)^2+N^2 ≤ a*z) :
    (t+z ≤ s-t/2*(q-1)+N → t ≤ s/√q+N) ∧
    (t ≤ s/√q+N → t-z ≤ s-t/2*(q-1)+N) := by
  have e := (tangent_error qp.le tn ap.le).trans b
  have m := abs_le.mp (le_of_mul_le_mul_left e ap)
  have eq : t ≤ s/√q+N ↔ (t-N)*√q ≤ s := by
    rw [←sub_le_iff_le_add,le_div_iff₀ (sqrt_pos.mpr qp)]
  rw [eq]
  constructor <;> intro h <;> linarith only [h,m.1,m.2]
#print axioms tangent_bracket
end OrdinaryWildThreeHalves.Calibration.Endpoints
