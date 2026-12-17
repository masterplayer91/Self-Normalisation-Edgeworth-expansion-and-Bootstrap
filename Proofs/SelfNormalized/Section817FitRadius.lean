import SelfNormalized.Section817FitMass
import SelfNormalized.Section811ThreeBand

/-! The same fourth-order width controls the whole vertical Fourier contour
with an explicit polynomial loss away from its real point. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem fit_width_scale (R : Table k) (J : Fin k → Fin p) (x : Rows n p)
    {r : ℝ} (hr : 1 ≤ r) (V : ℝ) :
    width (V*r) R J x ≤ r^6 * width V R J x := by
  have h2 := pow_le_pow_right₀ hr (by decide : 2 ≤ 6)
  have h4 := pow_le_pow_right₀ hr (by decide : 4 ≤ 6)
  have h6 := one_le_pow₀ (n:=6) hr
  have a := Kn
  have b := total_nn (raw J x-R)
  have e := e_non (av J x)
  have f := block_nn J x
  have aux : fourthCoef k (V*r) ≤ r^6 * fourthCoef k V := by
    unfold fourthCoef
    linarith only [mul_le_mul_of_nonneg_left h4
      (show 0 ≤ K * V^4 * 16 * k by positivity)]
  unfold width
  rw [mul_add, mul_add (r^6)]
  apply add_le_add
  · apply add_le_add
    · rw [← mul_assoc, ←mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right aux (by positivity)) f
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [h6, mul_le_mul_of_nonneg_left h4 (show 0 ≤ V^4 by positivity)]) b
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg V)]) e

theorem fit_abs_sum (θ : Vec k) {H : ℝ} (hH : 0 ≤ H)
    (bound : energy θ ≤ k*H^2) : (∑ j, |θ j|) ≤ k*H := by
  refine (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ (k : ℝ)*H)).mp ?_
  have s := sum_sq (fun j => |θ j|)
  simp only [sq_abs] at s
  exact s.trans ((mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (k:ℝ))).trans_eq (by ring))

theorem fit_radius (θ y : Vec k) (t : ℝ) {H : ℝ} (hH : 1 ≤ H)
    (th : energy θ ≤ k*H^2) (ts : |t| ≤ H) :
    tangentRadius (contour θ y) t ≤ 6 * (1+k) * H * (1+energy y) := by
  let m := ∑ j, ‖contour θ y j‖
  have mn : 0 ≤ m := sum_nonneg fun _ _ => norm_nonneg _
  have en := e_non y
  have hn : 0 ≤ H := by linarith
  have ms : m ≤ k*H + k + energy y := by
    have term (j : Fin k) : ‖contour θ y j‖ ≤ |θ j| + (1+y j^2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs (y j),sq_nonneg (|y j| - 1/2)]
    have h := sum_le_sum (s:=univ) (fun j _ => term j)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    unfold energy
    linarith only [h, fit_abs_sum θ hn th]
  have sq : √(|t|/2*m) ≤ |t|+m := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (|t|-m),mul_nonneg (abs_nonneg t) mn]
  change m+√(|t|/2*m) ≤ _
  have kn : 0 ≤ (k:ℝ) := by positivity
  linarith only [ms, ts, sq, hn, mul_le_mul_of_nonneg_left hH kn,
    mul_nonneg (mul_nonneg kn hn) en, mul_le_mul_of_nonneg_right hH en, en,kn]

def fitV (k : ℕ) (B H : ℝ) := 6*(B+1)*(1+k)*H

theorem fit_radius_scaled (θ y : Vec k) (t : ℝ) (bn : 0 ≤ B) {H : ℝ} (hH : 1 ≤ H)
    (th : energy θ ≤ k*H^2) (ts : |t| ≤ H) :
    (B+1)*tangentRadius (contour θ y) t ≤ fitV k B H * (1+energy y) :=
  (mul_le_mul_of_nonneg_left (fit_radius θ y t hH th ts)
    (by positivity : 0 ≤ B+1)).trans_eq (by unfold fitV;ring)

theorem fit_relative [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (2 * exp 1 * width (fitV k B H) (pop J P) J x *
        ((1+energy y)^6 * fade c κ T y)) := by
  have b := fit_radius_scaled θ (0 : Vec k) t bn hH eh sh
  simp only [energy,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero,mul_one] at b
  have a := fit_levelMass wgt bn θ t _ (pop_diag data J) J x b sm
  refine (damped_expansion data wgt bn kp cp gap J x θ y t g tp th ts
    (fit_radius_scaled θ y t bn hH eh sh)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right a (exp_nonneg _))
    (fit_width_scale _ J x (le_add_of_nonneg_right (e_non y)) _)
    (width_nn ..) (by positivity)).trans_eq (by unfold fade;ring)


end OrdinaryWildThreeHalves.EvenFit
end
