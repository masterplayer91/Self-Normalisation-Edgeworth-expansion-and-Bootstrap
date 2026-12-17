import SelfNormalized.Section838FouDamped
import SelfNormalized.Section838FouFee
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
two-term sample-Gram proxy, with the empirical Gaussian tilt.
No frequency truncation or separate bounds on the rows are assumed. -/
theorem fitted_signed_raw [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:total (raw J x-pop J P)≤1)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) (y:Vec k) :
    let a:=contour θ y
    ‖trialCF P F J x t r α a ν-proxyCF P F J x t r α a ν‖ ≤
      rawMass J x t θ*(2*frequencyFee (B:=B) P F x r α J (fitV k B H)*
        ((1+energy y)^6*exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)))):=by
  intro a
  have h0:=scheduled_bill P F J x t r α bn data θ 0 hH he sh sm
  simp only [energy,Pi.zero_apply,zero_pow (by decide:2≠0),sum_const_zero,add_zero,
    one_pow,one_mul] at h0
  have m:=chargeAt_bound P F J x t r α wt bn mm θ (h0.trans rs)
  have ef:=signed_decay P F J x t r α wt kp cp gap bn hH g tp ts θ th he rs mm y
  have b₁:=scheduled_bill P F J x t r α bn data θ y hH he sh sm
  refine ef.trans ((mul_le_mul (mul_le_mul_of_nonneg_right m (exp_nonneg _)) b₁
    (bill_nn ..) (by unfold rawMass;positivity)).trans_eq ?_)
  ring
#print axioms fitted_signed_raw
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
