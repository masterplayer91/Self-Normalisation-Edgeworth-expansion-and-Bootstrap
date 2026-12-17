import SelfNormalized.Section838FouBudget
import SelfNormalized.Section838FouGram
import SelfNormalized.Section838FouIntegrated
import SelfNormalized.Section838FouCompare
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

open WildOrthantGeometry (bil)
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

/-- Fourier estimate for the actual fitted statistic against its
two-term sample-Gram proxy, with the exact population Gaussian tilt.
No frequency truncation or separate bounds on the rows are assumed. -/
theorem fitted_signed [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:width (fitV k B H) (pop J P) J x≤1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) (y:Vec k) :
    let a:=contour θ y
    ‖trialCF P F J x t r α a ν-proxyCF P F J x t r α a ν‖ ≤
      exp (bil (pop J P) θ θ/2)*(2*exp 1*frequencyFee (B:=B) P F x r α J (fitV k B H)*
        ((1+energy y)^6*exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)))):=by
  intro a
  let u:=contour θ 0
  have d:∀j,pop J P j j=1:=fun j=>(gaussian_class_from_data P data).1 (J j) |>.2
  have radius:=fit_radius_scaled θ 0 t bn hH he sh
  simp only [energy,Pi.zero_apply,zero_pow (by decide:2≠0),sum_const_zero,add_zero,mul_one] at radius
  have hr: tangentRadius u t≤fitV k B H:=
    (le_mul_of_one_le_left (rad_pos u t) (by linarith:1≤B+1)).trans radius
  have m:rawMass J x t θ ≤ exp 1*exp (bil (pop J P) θ θ/2):=by
    rw [←fit_gaussian_real θ t _ d]
    exact (mul_le_mul_of_nonneg_left (fit_gram_real u t _ J x hr sm)
      (norm_nonneg (Complex.exp (correction u t)))).trans_eq (mul_left_comm _ _ _)
  have ef:=fitted_signed_raw P F J x t r α data wt bn mm kp cp gap g tp ts θ th hH he sh (small_total sm) rs y
  have nn:0≤frequencyFee (B:=B) P F x r α J (fitV k B H):=by
    have bn':0≤blockFourth J x:=block_nn J x
    have pn:=price_pos
    have fee:0≤marksFee P F x r α B:=by unfold marksFee;positivity
    unfold frequencyFee
    positivity
  refine ef.trans ((mul_le_mul_of_nonneg_right m (by positivity)).trans_eq ?_)
  ring
#print axioms fitted_signed
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
