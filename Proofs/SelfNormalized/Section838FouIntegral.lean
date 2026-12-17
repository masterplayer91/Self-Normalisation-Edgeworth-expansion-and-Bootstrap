import SelfNormalized.Section838FouSigned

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


/-- Positive Gaussian-windowed integral of the actual signed transform
discrepancy against the sample-Gram proxy. The right hand side uses the
population tilt and the same fitCost as the unsmoothing comparison. -/
theorem fitted_signed_integral [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:width (fitV k B H) (pop J P) J x≤1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16) (vp:0<v) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin k), ENNReal.ofReal
      (‖trialCF P F J x t r α (contour θ (fitFreq ξ)) ν-
        proxyCF P F J x t r α (contour θ (fitFreq ξ)) ν‖*exp (-(2*π^2*v*‖ξ‖^2)))) ≤
    ENNReal.ofReal (exp (bil (pop J P) θ θ/2)*(2*exp 1*frequencyFee (B:=B) P F x r α J (fitV k B H))*
      fitCost k (fitDecay (exp (-2)*c) κ) v T):=by
  let C:=exp (bil (pop J P) θ θ/2)*(2*exp 1*frequencyFee (B:=B) P F x r α J (fitV k B H))
  let a:=fitDecay (exp (-2)*c) κ
  have cn:0≤C:=by
    have bn':0≤blockFourth J x:=block_nn J x
    have pn:=price_pos
    have fee:0≤marksFee P F x r α B:=by unfold marksFee;positivity
    unfold C frequencyFee
    positivity
  have ap:0<a:=fit_decay_pos (by positivity) kp
  obtain ⟨hi,bd⟩:=fit_delta_L1 k ap vp T
  have h(ξ:EuclideanSpace ℝ (Fin k)):
      ‖trialCF P F J x t r α (contour θ (fitFreq ξ)) ν-
        proxyCF P F J x t r α (contour θ (fitFreq ξ)) ν‖ ≤ C*fitDelta a T ξ:=by
    have e:=fitted_signed P F J x t r α data wt bn mm kp cp gap g tp ts θ th hH he sh sm rs (fitFreq ξ)
    refine e.trans_eq ?_
    unfold C a fitDelta
    rw [fit_energy,min_comm,neg_mul];simp only [mul_assoc]
  refine le_trans (b:=∫⁻ ξ:EuclideanSpace ℝ (Fin k), ENNReal.ofReal
    (C*(fitDelta a T ξ*exp (-(2*π^2*v*‖ξ‖^2))))) ?_ ?_
  · apply lintegral_mono
    intro ξ
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h ξ) (exp_nonneg _)
  rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
    (ae_of_all _ (fun ξ=>by unfold fitDelta;positivity)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left bd cn)
#print axioms fitted_signed_integral
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
