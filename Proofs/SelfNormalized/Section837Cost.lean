import SelfNormalized.Section837Absorb
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open EvenFit (fitPrice fitDecay fitAbsorb)
variable {v w W X : ℝ}
theorem polynomial_price (ko : 1 ≤ k) (dn : 0 ≤ D) (en : 0 ≤ M)
    (big : 24*shrinkPower M ≤ fitDecay c κ*L^2) (cp : 0 < c) (kp : 0 < κ)
    (wn : 0 ≤ w) (an : 0 ≤ A) (hh : H^2 ≤ A*D) (U : ℝ)
    (kn : 0 ≤ K) (wnum : w ≤ K*(1+(k:ℝ))^9*X)
    (floor : exp (-1*k*D) ≤ Y) (size : exp (-D) ≤ X)
    (vn : 0 ≤ v) (density : v ≤ exp ((34*M)*D))
    (mass : 0 ≤ W) (mono : W ≤ Y) :
    let d := band (shrinkPower M) D k
    let T := L*(1+k)*√D
    fitPrice k (d^4) H w c κ T U * W + removePrice k (fitDecay c κ) T d (d^4) v ≤
      X * (inverseBase U κ c A K 1 ^ k * Y) := by
  have xn := (exp_pos _).le.trans size
  have yn := mass.trans mono
  have a : 0 ≤ lowBase U κ c A K := by
    unfold lowBase fourierBase costBase fitAbsorb radial tiltBase;positivity
  have b : 0 ≤ deletionBase (fitDecay c κ) 1 := by unfold deletionBase;positivity
  have j := low_bound ko dn (shrink_one en) big cp kp wn an hh U kn xn wnum
  have g := polynomial_removal ko dn en big size floor vn density
  refine (add_le_add (mul_le_mul j mono mass (by positivity)) g).trans ?_
  unfold inverseBase
  linarith only [mul_le_mul_of_nonneg_right (merge_power ko a b) (mul_nonneg xn yn)]
#print axioms polynomial_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
