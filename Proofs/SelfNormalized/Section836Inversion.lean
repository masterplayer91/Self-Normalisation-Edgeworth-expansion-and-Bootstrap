import SelfNormalized.Section836Powers
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open OrdinaryWildThreeHalves.EvenFit
variable {a c d v T w Y U : ℝ}
variable {Z W X : ℝ}

/-- Exponential base for the first, multiplicative, part of the bound. -/
def lowBase (U κ c A K : ℝ) :=
  fourierBase U κ c A * ((1+2*exp 1*K)*2^9)

theorem low_bound (ko : 1 ≤ k) (dn : 0 ≤ D) (mo : 1 ≤ M)
    (big : 24*M ≤ fitDecay c κ*L^2) (cp : 0 < c) (kp : 0 < κ)
    (wn : 0 ≤ w) (an : 0 ≤ A) (hh : H^2 ≤ A*D) (U : ℝ)
    (kn : 0 ≤ K) (xn : 0 ≤ X) (wnum : w ≤ K*(1+(k:ℝ))^9*X) :
    fitPrice k (band M D k ^4) H w c κ (L*(1+k)*√D) U ≤
      lowBase U κ c A K ^k * X := by
  have a : 0 ≤ fourierBase U κ c A := by
    unfold fourierBase costBase fitAbsorb radial tiltBase;positivity
  have h := fitted_price ko dn mo big cp kp wn an hh U
  have b := mul_le_mul (to_power ko (2*exp 1*K) (by positivity))
    (pow_le_pow_left₀ (by positivity) (k_linear k) 9) (by positivity) (by positivity)
  rw [←pow_mul (2:ℝ),Nat.mul_comm k 9,pow_mul,←mul_pow] at b
  refine h.trans ?_
  have v := mul_le_mul_of_nonneg_left wnum (show 0 ≤ 2*exp 1 by positivity)
  unfold lowBase
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg a k),
    mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg a k) xn)]

def inverseBase (U κ c A K Z : ℝ) :=
  2*(lowBase U κ c A K + deletionBase (fitDecay c κ) Z)

/-- The entire numerical RHS of raw_conditional. Here Y is the
lower-threshold Gaussian intersection, W the mass at the tangent vector,
X the sum of admitted column charges and v the density norm. -/
theorem inversion_price (ko : 1 ≤ k) (dn : 0 ≤ D) (mo : 1 ≤ M)
    (big : 24*M ≤ fitDecay c κ*L^2) (cp : 0 < c) (kp : 0 < κ)
    (wn : 0 ≤ w) (an : 0 ≤ A) (hh : H^2 ≤ A*D) (U : ℝ)
    (kn : 0 ≤ K) (wnum : w ≤ K*(1+(k:ℝ))^9*X)
    (ml : 2*(1+C) ≤ M) (floor : exp (-C*k*D) ≤ Y) (size : exp (-D) ≤ X)
    (zn : 0 ≤ Z) (vn : 0 ≤ v) (density : v ≤ Z^k)
    (mass : 0 ≤ W) (mono : W ≤ Y) :
    let d := band M D k
    let T := L*(1+k)*√D
    fitPrice k (d^4) H w c κ T U * W + removePrice k (fitDecay c κ) T d (d^4) v ≤
      X * (inverseBase U κ c A K Z ^ k * Y) := by
  have xn := (exp_pos _).le.trans size
  have yn := mass.trans mono
  have a : 0 ≤ lowBase U κ c A K := by
    unfold lowBase fourierBase costBase fitAbsorb radial tiltBase;positivity
  have b : 0 ≤ deletionBase (fitDecay c κ) Z := by unfold deletionBase;positivity
  have j := low_bound ko dn mo big cp kp wn an hh U kn xn wnum
  have g := relative_remove ko dn mo big ml floor size zn vn density
  refine (add_le_add (mul_le_mul j mono mass (by positivity)) g).trans ?_
  unfold inverseBase
  linarith only [mul_le_mul_of_nonneg_right (merge_power ko a b) (mul_nonneg xn yn)]
#print axioms inversion_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
