import SelfNormalized.Section838Taylor
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
theorem diff_cont (law:dataClass P M κ U) (fac:∀i j,(∑l,F i l*F j l)=correl P i j):
    Continuous (diff P F):=by
  unfold diff affinePartial affineLayer
  apply continuous_finset_sum;intro i _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum;intro J _
  let V:=fitDual P (coreIndex J) (fun a=>F (coreIndex J a))
  have iv: Integrable (fitLinear (dualSum V)) (fitStd p) :=
    integrableOn_univ.mp (lin_int _ _)
  exact (cone_cont law fac (coreIndex J) iv).neg

variable [NeZero p] (h:Central P F M κ U η (height η p) s)
include h
theorem Central.derivative : HasDerivAt (gaussianMaxCDF F) (diff P F s) s:=by
  let l:=√(logSize 1 p)
  let C:=jointBudget κ U η 1 * l^2
  have lp:0<l:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one _ _))
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε ep
  have ct:Tendsto (fun x:ℝ=>C* |x|) (𝓝 0) (𝓝 0):=by
    simpa using ((show Continuous (fun x:ℝ=>C* |x|) by fun_prop).continuousAt (x:=0)).tendsto
  filter_upwards [ct.eventually (gt_mem_nhds ep),lt_mem_nhds (show -(1/l)<0 by
    exact neg_neg_of_pos (by positivity))] with x hx sm
  simp only [smul_eq_mul,Real.norm_eq_abs]
  have b:=h.taylor (c:=1) zero_le_one (t:=s+x) (show s-(s+x)≤1/l by linarith)
  rw [add_sub_cancel_left,mul_comm (diff P F s)] at b
  refine b.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)))
  change jointBudget κ U η 1 * (l*x)^2 ≤ C* |x| *  |x|
  rw [mul_assoc C,←pow_two,_root_.sq_abs]
  unfold C
  exact le_of_eq (by ring)

theorem Central.slope_low (cp:0<c) (sec:Secant U η c):
    √(logSize 1 p)/c≤diff P F s:=by
  let l:=√(logSize 1 p)
  have ep:=h.ep
  have lp:0<l:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one _ _))
  have sm:∀ᶠ d in 𝓝[>] (0:ℝ),d<c*(η/2)/l:=
    nhdsWithin_le_nhds (gt_mem_nhds (show 0<c*(η/2)/l by positivity))
  apply ge_of_tendsto h.derivative.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,sm] with d hd small
  rw [smul_eq_mul,inv_mul_eq_div]
  exact sec p P F h.law h.fac h.lower h.upper hd
    (by rw [mul_comm];exact (le_div_iff₀ lp).mp small.le)

#print axioms Central.slope_low
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
