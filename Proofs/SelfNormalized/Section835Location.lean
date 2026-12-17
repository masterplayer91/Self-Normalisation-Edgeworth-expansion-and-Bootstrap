import SelfNormalized.Section835Prefactor
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

def cMass (Z W c : ℝ) := Z*(1+c)*exp (W*c+c^2)
def cHeight (W : ℝ) := (1+W)^2

theorem lower_central {root W c Z : ℝ}
    (dn : 1 ≤ D) (lp : 1 ≤ root) (ld : root ≤ √D)
    (wn : 0 ≤ W) (cn : 0 ≤ c) (zn : 0 ≤ Z)
    (low : s-t ≤ c/root) (ts : t ≤ s) (height : max s 0 ≤ W*root)
    (bound : ∀ u, s ≤ u → (p:ℝ)*exp (-(u^2)/2) ≤ Z*(1+|u|)) :
    CentralBound p t D (cMass Z W c) (cHeight W) := by
  let v := max t 0
  let d := c/root
  have lp' := zero_lt_one.trans_le lp
  have hn : 0 < D := zero_lt_one.trans_le dn
  have vn : 0 ≤ v := le_max_right ..
  have hw : v ≤ W*root := (max_le_max ts le_rfl).trans height
  have vcap : 1+v ≤ (1+W)*√D := by
    have hx : 1 ≤ √D := lp.trans ld
    have hy : v ≤ W*√D := hw.trans (mul_le_mul_of_nonneg_left ld wn)
    linarith only [hx,hy]
  have dz : 0 ≤ d := by unfold d;positivity
  have dc : d ≤ c := div_le_self cn lp
  have h : s ≤ v+d := by unfold d; linarith only [low,show t ≤ v from le_max_left ..]
  have vd : v*d ≤ W*c := (mul_le_mul_of_nonneg_right hw dz).trans_eq (by
    unfold d;field_simp;ring)
  have gap : -v^2/2 ≤ -((v+d)^2)/2+(W*c+c^2) := by
    nlinarith only [vd,pow_le_pow_left₀ dz dc 2,sq_nonneg c]
  have hs := bound (v+d) h
  rw [abs_of_nonneg (add_nonneg vn dz)] at hs
  refine ⟨hn,by unfold cMass;positivity,by unfold cHeight;positivity,?_,?_⟩
  · refine (pow_le_pow_left₀ (by positivity) vcap 2).trans_eq ?_
    rw [mul_pow,sq_sqrt hn.le];rfl
  · calc
      _ ≤ (p:ℝ)*exp (-((v+d)^2)/2+(W*c+c^2)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr gap) (Nat.cast_nonneg _)
      _ = p*exp (-((v+d)^2)/2)*exp (W*c+c^2) := by rw [exp_add,mul_assoc]
      _ ≤ Z*(1+(v+d))*exp (W*c+c^2) := mul_le_mul_of_nonneg_right hs (exp_nonneg _)
      _ ≤ Z*((1+c)*(1+v))*exp (W*c+c^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith only [dc,mul_nonneg cn vn]) zn) (exp_nonneg _)
      _ = _ := by unfold cMass v;ring

#print axioms lower_central
end OrdinaryWildThreeHalves.Calibration.Endpoints
