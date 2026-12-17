import SelfNormalized.Section819OneLocal
import SelfNormalized.Section817FitNoise
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

def fitProb (ν : ProbabilityMeasure ℝ) (n : ℕ) := fitSignLaw ν n 1

instance fitProb_prob (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (fitProb ν n) :=
  isProbabilityMeasure_map (by fun_prop : Measurable (fun w:Vec n => ((1:ℝ),w))).aemeasurable

def fitOrthant (ν : ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (v : ℝ≥0) (q : Vec k) :=
  ∫ y in orthant q, smDens (fitProb ν n) (fun _ => 1) (fitTrial J x t) v y

def tangentCF (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  ∫w,Complex.exp (correction a t+signedTangent a t J x w 1) ∂sample ν n

theorem tangent_eq (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    tangentCF ν a t J x=Complex.exp (correction a t)*oneWave ν a t J x := by
  simp only [tangentCF,Complex.exp_add,integral_const_mul,tangent_integral,
    Complex.ofReal_one,one_mul,oneWave]

theorem response_eq (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :
    response a t R J x = Complex.exp (correction a t) * oneApprox a t R J x := by
  unfold response gaussian oneApprox;rw [Complex.exp_add,mul_assoc]

theorem fit_transform (ν:ProbabilityMeasure ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (a : Fin k → ℂ) :
    (∫ u, ((1:ℝ):ℂ)*Complex.exp (∑ j,a j*(fitTrial J x t u j : ℂ)) ∂fitProb ν n) =
      tangentCF ν a t J x := by
  have h := fit_trial_cont J x t
  rw [fitProb,fitSignLaw,integral_map (by fun_prop : Measurable (fun w : Vec n => ((1:ℝ),w))).aemeasurable
    (by apply Continuous.aestronglyMeasurable;fun_prop)]
  simp only [fit_trial_phase,Complex.ofReal_one,one_mul,tangentCF]

theorem wave_norm (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    ‖oneWave ν a t J x‖ ≤ scale ν a t J x :=by
  rw [oneWave,norm_prod]
  exact prod_le_prod (fun _ _=>norm_nonneg _) (fun _ _=>(le_max_left _ _).trans (le_max_left _ _))

theorem small_total {R:Table k} {J:Fin k→Fin p} {x:Rows n p} {V:ℝ}
    (sm : width V R J x ≤ 1/16) : total (raw J x - R) ≤ 1 := by
  have f:=fourth_nn k V
  have d:=block_nn J x
  have e:=show 0≤energy (av J x) from sum_nonneg fun _ _=>sq_nonneg _
  have r:=total_nn (raw J x-R)
  unfold width at sm
  linarith only [sm,mul_nonneg (div_nonneg f (Nat.cast_nonneg n)) d,
    mul_nonneg (pow_nonneg (sq_nonneg V) 2) r,mul_nonneg (sq_nonneg V) e]

theorem damped_expansion [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (wgt:weightClass ν B) (bn:0≤B) (match3:Matches ν) (kp:0<κ) (cp:0<c) (gap:ScalarGap ν c)
    (J:Fin k↪Fin p) (x:Rows n p) (θ y:Vec k) (t:ℝ) {I:Finset (Fin n)} {T:ℝ}
    (g:Geometry (centeredDesign J x) I B T (κ/8)) (tp:0<T)
    (th:energy θ≤(T/2)^2) (ts:|t|≤T/2) {V:ℝ}
    (bd:(B+1)*tangentRadius (contour θ y) t ≤ V) (sm : total (raw J x-pop J P)≤1):
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      levelMass ν θ t (pop J P) J x * fade c κ T y * (4*width V (pop J P) J x) := by
  rw [tangent_eq,response_eq,←mul_sub,norm_mul]
  have w:=mul_le_mul_of_nonneg_left
    (expansion wgt bn match3 (contour θ y) t _ (pop_diag data J) J x bd sm)
    (norm_nonneg (Complex.exp (correction (contour θ y) t)))
  rw [←mul_assoc] at w
  refine w.trans ?_
  rw [correction_eq]
  unfold levelMass;conv_rhs => lhs;rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fourier_envelope data wgt kp cp gap J x θ y t g tp th ts)
      (norm_nonneg (Complex.exp (correction (contour θ 0) t)) )) (mul_nonneg (by norm_num:(0:ℝ)≤4) (width_nn (pop J P) J x V))
theorem fit_relative [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (sm : width (fitV k B H) (pop J P) J x ≤ 1/16) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (2 * exp 1 * (4*width (fitV k B H) (pop J P) J x) *
        ((1+energy y)^6 * fade c κ T y)) := by
  have b := fit_radius_scaled θ (0 : Vec k) t bn hH eh sh
  simp only [energy,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero,mul_one] at b
  have a := fit_levelMass wgt bn θ t _ (pop_diag data J) J x b sm
  refine (damped_expansion data wgt bn match3 kp cp gap J x θ y t g tp th ts
    (fit_radius_scaled θ y t bn hH eh sh) (small_total sm)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right a (exp_nonneg _))
    (mul_le_mul_of_nonneg_left (fit_width_scale _ J x (le_add_of_nonneg_right (e_non y)) _) (by norm_num : (0:ℝ)≤4))
    (mul_nonneg (by norm_num:(0:ℝ)≤4) (width_nn ..)) (by positivity)).trans_eq (by unfold fade;ring)


end OrdinaryWildThreeHalves.EvenFit.One
