import ScalarBandJoins
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Complex
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder EndpointVariance ShiftedInversion
set_option maxHeartbeats 1000000
def amplitude :ℝ :=256*(1+256*24)

def tangentM {p} (P:RowLaw p) (j:Fin p) (r τ x:ℝ) (n:ℕ) (z:ℂ):ℂ:=
  (∫y,Complex.exp (z*(tangentRow j r τ x y:ℂ)) ∂(P:Measure _))^n
def signedM (β x:ℝ) (z:ℂ):ℂ:=Complex.exp (z^2/2)*(1+(β:ℂ)*(z^3/6-(x:ℂ)*z^2/2))

theorem tangentM_meas {p} (P:RowLaw p) (j:Fin p) (r τ x a:ℝ) (n:ℕ):
    Measurable (fun t=>tangentM P j r τ x n (line a t)):=by
  apply Measurable.pow_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  dsimp [line,Function.uncurry]
  have hm:Measurable (fun w:ℝ×Vec p=>tangentRow j r τ x w.2):=(tangent_meas ..).comp measurable_snd
  fun_prop

theorem signedM_meas (β x a:ℝ):Measurable (fun t=>signedM β x (line a t)):=by unfold signedM line;fun_prop

theorem damped_low {p n:ℕ} (P:RowLaw p) (j:Fin p) {q M τ r h x a t:ℝ} (hn:0<n)
    (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (x0:0≤x) (xh:x≤h) (ah:|a|≤h) (hτ:r*h*τ=1)
    (nr:(n:ℝ)*r^2=1) :
    let Y:=1+|t|/h
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let C:=(24+136*Real.exp 2/24)*(1+M)
    let A:=1+C+2*(1+|γ|)^2+2*C^2
    let E:=2*Real.exp 1*A*n*((r*h)^q)+γ^2*r^2*h^6
    16*A*n*((r*h)^q*Y^8)≤1 → |γ| *r*(h*Y)^3≤1 →
    ‖tangentM P j r τ x n (line a t)-signedM (γ*r) x (line a t)‖≤
      Real.exp (a^2/2)*amplitude*E*Real.exp (-t^2/4):=by
  intro Y γ C A E lim skew
  have e:=scalar_signed_transform P j (line a t) hn hq q4 mom std τ1 r0 h1 x0 xh (by simpa using ah) hτ nr
  simp only [line_re,line_im] at e
  specialize e lim skew
  have e' : ‖tangentM P j r τ x n (line a t)-signedM (γ*r) x (line a t)‖≤
       Real.exp ((a^2-t^2)/2)*(2*Real.exp 1*A*n*((r*h)^q*Y^8)+γ^2*r^2*(h*Y)^6):=by
    convert e using 3
    · apply congrArg (fun u:ℂ=>u^n);apply integral_congr_ae;filter_upwards with y
      dsimp [tangentRow];push_cast;ring
    · dsimp [signedM];push_cast;ring
  have h0:0<h:=by linarith
  have y1:1≤Y:=by dsimp [Y];linarith only [div_nonneg (abs_nonneg t) h0.le]
  have y6:=pow_le_pow_right₀ y1 (by decide:6≤8)
  have bound:2*Real.exp 1*A*n*((r*h)^q*Y^8)+γ^2*r^2*(h*Y)^6≤E*Y^8:=by
    rw [mul_pow]
    have yy:=mul_le_mul_of_nonneg_left y6 (by positivity:0≤γ^2*r^2*h^6)
    dsimp [E];linarith only [yy]
  have damping:=weighted_gaussian_damping t h1
  have M0:0≤M:=(integral_nonneg (fun y:Vec p=>rpow_nonneg (abs_nonneg (y j)) q)).trans (mom j).2
  have A0:0≤A:=by dsimp [A,C];positivity
  have E0:0≤E:=by dsimp [E];positivity
  calc _ ≤ _ :=e'
       _ ≤ Real.exp ((a^2-t^2)/2)*(E*Y^8):=mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
       _ = (Real.exp (a^2/2)*E)*(Y^8*Real.exp (-t^2/2)):=by rw [show (a^2-t^2)/2=a^2/2+-t^2/2 by ring,Real.exp_add];ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left damping (mul_nonneg (Real.exp_pos _).le E0)).trans_eq (by dsimp [amplitude];ring)
end SelfNormalized.ScalarTangent
