import SelfNormalized.Section839TailFouGaussian
import SelfNormalized.Section839TailFouShift
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

theorem allowance_nn (B V:ℝ):0≤allowance P F J x r α B V:=by
  have bn':0≤blockFourth J x:=block_nn J x
  have pn:=price_pos
  have fee:0≤marksFee P F x r α B:=by unfold marksFee;positivity
  have wn:=fourth_nn k V
  have tn:=total_nn (raw J x-pop J P)
  have an:=e_non (av J x)
  unfold allowance frequencyFee width
  positivity

/-- Relative transform comparison against the population Hermite
polynomial, with the complete linear change of covariance. -/
theorem fitted_response [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:width (fitV k B H) (pop J P) J x≤1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) (y:Vec k) :
    let a:=contour θ y
    ‖trialCF P F J x t r α a ν-refitResponse P F J x t r α a ν‖ ≤
      exp (bil (pop J P) θ θ/2)*(2*exp 1*allowance P F J x r α B (fitV k B H)*
        ((1+energy y)^6*exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)))):=by

  intro a
  have md:=phase_le P F J x t r α data wt bn mm kp cp gap g tp ts θ th hH he sh sm rs y
  have gp:=population_phase_le P J t data kp cp θ y T
  have hr:= (le_mul_of_one_le_left (rad_pos a t) (by linarith:1≤B+1)).trans
    (fit_radius_scaled θ y t bn hH he sh)
  have est:=compare_transform P F J x t r α a wt bn mm hr md gp
  have b:=scheduled_bill P F J x t r α bn data θ y hH he sh (small_total sm)
  have w:=fit_width_scale (pop J P) J x (le_add_of_nonneg_right (e_non y)) (fitV k B H)
  refine est.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add b w) (by norm_num : (0:ℝ)≤4)) ((norm_nonneg _).trans gp)).trans ?_)
  have ep:1≤exp 1:=one_le_exp zero_le_one
  have nn:=allowance_nn P F J x r α B (fitV k B H)
  have en:=e_non y
  let V:=fitV k B H
  let d:=exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2))
  let C:=exp (bil (pop J P) θ θ/2)*(2*allowance P F J x r α B V*((1+energy y)^6*d))
  have cn:0≤C:=by unfold C V d;positivity
  refine le_trans (b:=C) (le_of_eq ?_) ((le_mul_of_one_le_left cn ep).trans_eq ?_)
  · unfold C V d phaseCeiling allowance
    ring
  · unfold C V d
    ring

#print axioms fitted_response
end OrdinaryWildThreeHalves.EvenFit.One.Refit
