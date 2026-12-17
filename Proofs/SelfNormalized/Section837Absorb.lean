import SelfNormalized.Section836Main
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open EvenFit (fitStripPrice)
def shrinkPower (A : ℝ) := 4+68*A

theorem shrink_one (an : 0 ≤ A) : 1 ≤ shrinkPower A := by unfold shrinkPower;linarith

/-- Polynomial dimension losses in L² can be absorbed by changing
the auxiliary window before applying the Fourier inequality. -/
theorem shrink_product (ko : 1 ≤ k) (dn : 0 ≤ D) (an : 0 ≤ A)
    (size : exp (-D) ≤ r) (floor : exp (-1*k*D) ≤ Y)
    (bound : V ≤ exp ((34*A)*D)) :
    (1+V)*√(band (shrinkPower A) D k) ≤ 2*(r*Y) := by
  have eo := Real.one_le_exp_iff.mpr (show 0 ≤ (34*A)*D by positivity)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast ko
  have s : 1+V ≤ 2*exp ((34*A)*D) := by linarith only [eo,bound]
  refine (mul_le_mul_of_nonneg_right s (sqrt_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul size floor (exp_pos _).le ((exp_pos _).le.trans size))
  unfold band shrinkPower
  rw [Real.sqrt_eq_rpow,←Real.exp_mul,←exp_add,←exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right k1 dn,
    mul_le_mul_of_nonneg_right k1 (mul_nonneg an dn)]

theorem polynomial_removal (ko : 1 ≤ k) (dn : 0 ≤ D) (an : 0 ≤ A)
    (big : 24*shrinkPower A ≤ a*L^2)
    (size : exp (-D) ≤ r) (floor : exp (-1*k*D) ≤ Y)
    (vn : 0 ≤ V) (bound : V ≤ exp ((34*A)*D)) :
    let b := band (shrinkPower A) D k
    removePrice k a (L*(1+k)*√D) b (b^4) V ≤
      deletionBase a 1 ^ k * (r*Y) := by
  obtain ⟨dp,du,drop⟩ := band_scale (zero_le_one.trans (shrink_one an)) dn big k
  have s := shrink_product ko dn an size floor bound
  have t := removal_bound dp du vn drop
  let W := (1+(k:ℝ))*(√(stripBase a)+1)
  have wn : 0 ≤ W := by unfold W;positivity
  have g := to_power ko (√(stripBase a)+1) (by positivity)
  have u : (2:ℝ) ≤ (2*(1+1))^k := by
    simpa only [one_pow,show (1:ℝ)+1=2 by norm_num] using
      merge_power ko (zero_le_one : (0:ℝ) ≤ 1) (zero_le_one : (0:ℝ) ≤ 1)
  have v : 2*W ≤ (deletionBase a 1)^k := by
    unfold deletionBase W
    rw [mul_pow,mul_pow (2*(1+1):ℝ),←mul_assoc]
    exact mul_le_mul (mul_le_mul u (k_linear k) (by positivity) (by positivity)) g
      (by positivity) (by positivity)
  have nn := mul_nonneg ((exp_pos _).le.trans size) ((exp_pos _).le.trans floor)
  refine t.trans (le_trans ?_ (mul_le_mul_of_nonneg_right v nn))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right s wn).trans_eq (by ring))
  exact le_of_eq (by unfold W;ring)
#print axioms polynomial_removal
end OrdinaryWildThreeHalves.Calibration.Endpoints
