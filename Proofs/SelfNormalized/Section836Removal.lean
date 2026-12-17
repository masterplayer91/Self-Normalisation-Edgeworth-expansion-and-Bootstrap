import SelfNormalized.Section836Scale
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}
def stripBase (a : ℝ) :=
  exp (1/2)*((√(2*π))⁻¹*√(π/a)+1) + 2/√(2*π)
def removePrice (k : ℕ) (a T d v Y : ℝ) :=
  (√(k*fitStripPrice a T d)+k*(v/d^2))+
  Y*(√(k*(2*d/√(2*π)))+k*(v/d^2))

theorem one_strip {u G : ℝ} (k : ℕ) (dp : 0 < d) (du : d ≤ 1)
    (gn : 0 ≤ G) (cover : u ≤ G*d) :
    √(k*u)+k*(d^4/d^2) ≤ (1+(k:ℝ))*(√G+1)*√d := by
  have kl : √(k:ℝ) ≤ 1+k := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) k]⟩
  have s1 : √(k*u) ≤ (1+(k:ℝ))*√G*√d := by
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left cover (Nat.cast_nonneg k))).trans ?_
    rw [sqrt_mul (by positivity),sqrt_mul gn,←mul_assoc]
    gcongr
  have d2 : d^4/d^2 ≤ √d := by
    rw [show d^4/d^2 = d^2 by field_simp;ring]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt dp.le,←pow_mul]
    exact (pow_le_pow_of_le_one dp.le du (by decide : 1 ≤ 2*2)).trans (by simp)
  linarith only [s1,mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg (α:=ℝ) k),sqrt_nonneg d]

theorem removal_bound (dp : 0 < d) (du : d ≤ 1) (yn : 0 ≤ Y)
    (drop : exp (-(a*T^2)) ≤ (d^4)^(6+k)) :
    removePrice k a T d (d^4) Y ≤ (1+Y)*(1+k)*(√(stripBase a)+1)*√d := by
  have ad : exp (-a*T^2) ≤ d := by
    rw [neg_mul]
    refine drop.trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one dp.le du (by omega : 1 ≤ 4*(6+k))).trans (by simp)
  have n : 0 ≤ stripBase a := by unfold stripBase; positivity
  have s : fitStripPrice a T d ≤ stripBase a*d := by
    unfold fitStripPrice stripBase
    linarith only [mul_le_mul_of_nonneg_left ad (exp_pos (1/2)).le,
      show 0 ≤ (2/√(2*π))*d by positivity]
  have h : 2*d/√(2*π) ≤ stripBase a*d := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dp.le
  exact (add_le_add (one_strip k dp du n s)
    (mul_le_mul_of_nonneg_left (one_strip k dp du n h) yn)).trans_eq (by ring)
#print axioms removal_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
