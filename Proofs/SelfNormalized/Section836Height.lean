import SelfNormalized.Section836Entry
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {a h V T : ℝ}
open EvenFit (fitV)

theorem contour_height (k : ℕ) (dd : 1 ≤ D) (kp : 0 < κ)
    (h0 : h^2 ≤ C*D) (t0 : |t| ≤ h) (ap : 1 ≤ a)
    (ah : C ≤ a^2) (ag : 2*((1/κ)/κ*C+1) ≤ a^2)
    (ab : 2*a ≤ L) :
    let H := a*√D
    let T := L*(1+k)*√D
    1 ≤ H ∧ |t| ≤ H ∧ |t| ≤ T/2 ∧
      2*(((1/κ)/κ)*((k:ℝ)*h^2)+k) ≤ k*H^2 ∧
      2*(((1/κ)/κ)*((k:ℝ)*h^2)+k) ≤ (T/2)^2 := by
  intro H T
  have dp := zero_lt_one.trans_le dd
  have an := zero_lt_one.trans_le ap
  have lp : 0 < L := lt_of_lt_of_le (by positivity) ab
  have hn : 0 ≤ H := by unfold H;positivity
  have eq : H^2 = a^2*D := by unfold H;rw [mul_pow,sq_sqrt dp.le]
  have height : h ≤ H := le_of_sq_le_sq
    (h0.trans ((mul_le_mul_of_nonneg_right ah dp.le).trans_eq eq.symm)) hn
  have cover : (1+k)*H ≤ T/2 := by
    unfold T H
    linarith only [mul_le_mul_of_nonneg_right ab (show 0 ≤ (1+(k:ℝ))*√D by positivity)]
  have hor := t0.trans height
  have ell : 2*(((1/κ)/κ)*((k:ℝ)*h^2)+k) ≤ k*H^2 := by
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right ag (show 0 ≤ (k:ℝ)*D by positivity),
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ (k:ℝ)*(1/κ/κ) by positivity),
      mul_le_mul_of_nonneg_left dd (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨one_le_mul_of_one_le_of_one_le ap (Real.one_le_sqrt.mpr dd), hor,
    hor.trans ((le_mul_of_one_le_left hn (by simp : (1:ℝ) ≤ 1+k)).trans cover),ell,
    ell.trans ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) cover 2)
  rw [mul_pow (1+(k:ℝ)) H]
  exact mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ (1+(k:ℝ))^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) (sq_nonneg _)

theorem fit_radius (k : ℕ) (B a D : ℝ) :
    fitV k B (a*√D) = (6*(B+1)*a)*(1+k)*√D := by unfold fitV;ring
#print axioms contour_height
end OrdinaryWildThreeHalves.Calibration.Endpoints
